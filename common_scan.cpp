// g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp common_scan.cpp -o /tmp/common-scan
// /tmp/common-scan > /tmp/common.csv
// Use the same offset x at all widths. Fold each run before grouping
// the signed pairs by width range, interval length or power of two.
#define UPPER_SPAN
#include "upper_scan.cpp"
#include <cstdint>

namespace {
using namespace mix_log;
using Word = std::uint64_t;
constexpr int limit = 4096;
constexpr int orders = 18;  // 2^17 ≤ U < 2^18 in both examples
constexpr i64 quantum = i64(1) << 28;  // 2^-30 in the 2^58 log representation

i128 magnitude(i128 a) { return a < 0 ? -a : a; }

// Unsigned sums avoid implementation-dependent signed overflow.
// The checked total absolute mass fits in a signed word.
i128 decode(Word a) { return (a>>63) ? -i128(~a)-1 : i128(a); }

struct Profile {
    int first, m;
    std::vector<Word> z;  // decreasing t, increasing shift
    Profile(const Bands& bands, int start, int end) : first(start), m(end), z(end-start) {
        i128 total = 0;
        for (int t = first; t < m; ++t) {
            const auto h = bands.hit(t, 1);
            const i128 mid = (h.lo+h.hi)/2;
            const i128 v = (mid+(mid < 0 ? -quantum/2 : quantum/2))/quantum;
            require(h.lo >= (v-1)*quantum && h.hi <= (v+1)*quantum,
                    "band rounding exceeds one unit");
            z[m-1-t] = Word(v);
            total += magnitude(v);
        }
        require(total < i128(1)<<63, "band mass exceeds signed word");
    }
};

struct Width {
    int u, coeff;
    std::vector<Word> steps;
    Width(int u, int coeff, int n)
        : u(u), coeff(coeff), steps(std::min(u,n)+1) {}

    // For a fixed positive multiple ku, t = ku-y is a hit at y.
    // Transpose the hit loop so consecutive offsets read adjacent bands.
    void collect(const Profile& z, int left, int right) {
        const int n = int(steps.size())-1;
        for (int k = left/u+1; k*u < right+n; ++k) {
            const int lo = std::max(1, k*u-right+1);
            const int hi = std::min(n, k*u-left);
            if (lo > hi) continue;
            Word* const out = steps.data()+lo;
            const Word* const src = z.z.data()+(z.m-1-k*u+lo);
            if (k%2) {
                #pragma omp simd
                for (int i = 0; i <= hi-lo; ++i) out[i] += src[i];
            } else {
                #pragma omp simd
                for (int i = 0; i <= hi-lo; ++i) out[i] -= src[i];
            }
        }
    }

    // Only the last hit can be unpaired. Its parity is counted from
    // the block beginning at first, independently at each offset.
    Word last(const Profile& z, int y) const {
        const int k = (z.m+y-1)/u, t = k*u-y;
        if (t < z.first || (t-z.first)/u%2) return 0;
        const Word v = z.z[z.m-1-t];
        return k%2 ? v : -v;
    }
};

void collect_all(const Profile& z, std::vector<Width>& widths, int tile) {
    // Reuse a tile of bands across widths before moving to the next tile.
    #pragma omp parallel
    for (int l = z.first; l < z.m; l += tile) {
        const int r = std::min(l+tile, z.m);
        #pragma omp for schedule(dynamic,8)
        for (int i = 0; i < int(widths.size()); ++i) widths[i].collect(z, l, r);
    }
}

Bounds enclose(i128 center, i128 radius) {
    return {(center-radius)*quantum, (center+radius)*quantum};
}

struct Cost {
    i128 paired = 0, edge = 0, width_abs = 0, edge_abs = 0;
    i128 err = 0, edge_err = 0;
    std::array<i128, 32> dyadic{}, v2{};
    std::vector<i128> lengths;

    void add(int bin, int exponent, int length, int charge, int c, i128 p, i128 e) {
        paired += p;
        edge += e;
        width_abs += magnitude(p);
        edge_abs += magnitude(e);
        dyadic[bin] += p;
        v2[exponent] += p;
        lengths[length] += p;
        // Each band is enclosed within one rounding unit. At each
        // surviving offset there are <= charge hits and <= one edge.
        edge_err += i128(length)*std::abs(c);
        err += i128(length)*std::abs(c)*charge;
    }

    void print(int m, int x) const {
        i128 d = 0, l = 0, v2cost = 0;
        for (auto v:dyadic) d += magnitude(v);
        for (auto v:lengths) l += magnitude(v);
        for (auto v:v2) v2cost += magnitude(v);
        std::cout << m << ',' << x;
        // A sum of group magnitudes incurs at most the total of
        // the radii before grouping. Clamp nonnegative intervals at zero.
        for (auto b : {enclose(width_abs,err).absolute(),
                       enclose(edge_abs,edge_err).absolute(),
                       enclose(paired,err), enclose(edge,edge_err),
                       enclose(d,err).absolute(), enclose(l,err).absolute(),
                       enclose(v2cost,err).absolute()})
            b.print();
        for (int k = 0; k < orders; ++k)
            enclose(v2[k],err).print();
        std::cout << '\n';
    }
};

void accumulate(const Profile& z, const Width& w, int a, std::vector<Cost>& result) {
    const int u = w.u, c = w.coeff, n = int(w.steps.size())-1;
    const int bin = 31-__builtin_clz(u/a), charge = (z.m-z.first+u-1)/u;
    std::vector<i128> paired(n+1), edge(n+1);
    for (int y = 1; y <= n; ++y) {
        const Word e = w.last(z,y);
        paired[y] = paired[y-1] + decode(w.steps[y]-e)*c;
        edge[y] = edge[y-1] + decode(e)*c;
    }
    for (int x = 1; x < int(result.size()); ++x) {
        const int r = x%(2*u), lo = std::max(0,r-u), hi = std::min(r,u);
        result[x].add(bin,__builtin_ctz(u),hi-lo,charge,c,paired[hi]-paired[lo],edge[hi]-edge[lo]);
    }
}

std::vector<Cost> costs(int n) {
    std::vector<Cost> result(n+1);
    for (int x = 1; x <= n; ++x) result[x].lengths.resize(x+1);
    return result;
}

void test_common() {
    constexpr int m = 31, start = 2, n = 130;
    const Bands bands(m,start);
    const Profile z(bands,start,m);
    std::vector<Width> widths;
    for (int u = 1; u <= m+1; ++u) widths.emplace_back(u,u%2 ? 7 : -5,n);
    collect_all(z,widths,7);
    for (const auto& w:widths) {
        auto result = costs(n);
        accumulate(z,w,1,result);
        Bounds p, e;
        for (int x = 1; x <= n; ++x) {
            Step s;
            p += s.add(bands,start,m,x,w.u,w.coeff);
            e += s.edge;
            auto& q = result[x];
            const auto P = enclose(q.paired,q.err), E = enclose(q.edge,q.edge_err);
            // The direct calculation counts rounding through all steps,
            // even when folded intervals are empty. Require intersection.
            require(P.lo <= p.hi && p.lo <= P.hi && E.lo <= e.hi && e.lo <= E.hi,
                    "folded scan disagrees with direct sum");
        }
    }
}
void run_common(int m) {
    const int a = 15*level(m), k = 5*level(m)-1;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    const int r = p/a, d = r+1, e = r+2, start = a*e;
    std::vector<int> b(e+1), coeff(2*a*r+1);
    auto w = weights(k, 2*a);
    for (int i = 1; i <= r; ++i) {
        const int v = i == 1 ? 1 : -b[i];
        if (!v) continue;
        for (int h = i, z = v; h <= e; h += i, z = -z) b[h] += z;
        for (int q = a; q < 2*a; ++q) {
            coeff[q*i] -= w[q]*v;
            coeff[(q+1)*i] += w[q]*v;
        }
    }
    require(b[d] && b[e] && w[a] && start <= (a+1)*d && e <= 2*r, "unexpected front");
    const int c = -w[a]*b[d];
    coeff[start] += c;
    coeff[a*d] -= c;
    require(2*a*r < (1<<orders), "unexpected number of classes");
    std::vector<Width> widths;
    i64 mass = 0;
    for (int u = 1; u <= 2*a*r; ++u) if (coeff[u]) {
        require(u >= a, "unexpected width");
        widths.emplace_back(u,coeff[u],limit);
        mass += std::abs(coeff[u]);
    }
    // At most one visit per band per width in any folded interval.
    // Total rounded magnitude < 2^63 per width and mass < 2^21.
    // Radii also fit: at most 2^12 offsets times 2^27 bands and
    // coefficient mass < 2^21. Restoring 2^28 still fits in i128.
    require(mass < (1<<21) && m < (1<<27), "unexpected size");
    const Profile z(Bands(m,start),start,m);
    collect_all(z,widths,1<<20);
    auto result = costs(limit);
    for (const auto& width:widths) accumulate(z,width,a,result);
    for (int x = 1; x <= limit; ++x) result[x].print(m,x);
    std::cout.flush();
}

} // namespace

int main() try {
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    mix_log::init_table();
    self_test();
    test_common();
    std::cout << "m,x,width_abs_lo,width_abs_hi,edge_abs_lo,edge_abs_hi,"
                 "paired_lo,paired_hi,edge_lo,edge_hi,dyadic_abs_lo,dyadic_abs_hi,"
                 "length_abs_lo,length_abs_hi,v2_abs_lo,v2_abs_hi";
    for (int k = 0; k < orders; ++k)
        std::cout << ",class" << k << "_lo,class" << k << "_hi";
    std::cout << '\n';
    run_common(69694507);
    run_common(87931248);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
