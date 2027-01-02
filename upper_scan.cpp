// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp upper_scan.cpp -o /tmp/upper-scan
// /tmp/upper-scan > /tmp/upper.csv
// Pair consecutive hits at every width on Qe <= t < m. The row domain
// is m < j <= floor(m^2/(Qe)). Output intervals in billionths.
#include "mix_log.hpp"
#include <cstdlib>
#include <iostream>
#include <omp.h>

namespace {
using namespace mix_log;

struct Bounds {
    i128 lo = 0, hi = 0;
    Bounds& operator+=(Bounds b) {
        lo += b.lo;
        hi += b.hi;
        return *this;
    }
    Bounds absolute() const {
        return {std::max<i128>(0, std::max(lo, -hi)), std::max(-lo, hi)};
    }
    void print() const {
        std::cout << ',' << decimal(down(lo)) << ',' << decimal(-down(-hi));
    }
};

// Keep the exact 2^58-scale lower endpoint and a count of uncertain
// prime logs per quotient. Every t belongs to just one sieve block.
struct Bands {
    std::vector<i128> low;
    std::vector<int> count;
    Bands(int m, int start) : low(m), count(m) {
        const i64 n = i64(m)*m, last = n/start;
        require(last > m && last < (i64(1)<<37), "unexpected row range");
        int root = 0;
        while (i64(root+1)*(root+1) <= last) ++root;
        std::vector<bool> composite(root+1);
        std::vector<int> primes;
        for (int i = 3; i <= root; i += 2) if (!composite[i]) {
            primes.push_back(i);
            for (i64 j = i64(i)*i; j <= root; j += 2*i) composite[j] = true;
        }
        // Aim for 2^20 rows and extend to the end of a band.
        std::vector<int> cuts{m};
        while (cuts.back() > start) {
            const int next = n/(n/cuts.back()+(1<<20));
            require(next < cuts.back(), "empty sieve block");
            cuts.push_back(std::max(start, next));
        }
        #pragma omp parallel for schedule(dynamic,1)
        for (int i = 1; i < int(cuts.size()); ++i) {
            const i64 base = n/cuts[i-1], end = n/cuts[i];
            const i64 first = (base+1)|1;
            const int odds = (end-first+2)/2;
            std::vector<unsigned char> marked(odds);
            for (i64 p:primes) {
                if (p*p > end) break;
                i64 j = std::max(p*p, (base/p+1)*p);
                if (!(j&1)) j += p;
                for (int h = (j-first)/2; h < odds; h += p) marked[h] = 1;
            }
            i64 left = base;
            for (int t = cuts[i-1]-1; t >= cuts[i]; --t) {
                const i64 right = n/t;
                i128 z = (left-right)*i128(unit);
                int events = 0;
                for (i64 j = (left+1)|1; j <= right; j += 2) if (!marked[(j-first)/2]) {
                    z += row_log(j);
                    ++events;
                }
                low[t] = z;
                count[t] = events;
                left = right;
            }
        }
    }

    Bounds hit(int t, int weight) const {
        const i128 a = low[t], b = a + uncertainty*count[t];
        return weight > 0 ? Bounds{a*weight, b*weight} : Bounds{b*weight, a*weight};
    }
};

struct Step {
    i64 pairs = 0, edges = 0;
    Bounds hit_abs, paired, pair_abs, width_abs, edge, edge_abs, prefix_abs, dyadic_abs;

    Bounds add(const Bands& bands, int start, int m, int x, int u, int c) {
        const int k = (start+x+u-1)/u;
        const int sign = k%2 ? c : -c;
        int t = k*u-x;
        Bounds sum, bin;
        int upper = 2*start;
        for (; t+u < m; t += 2*u) {
            // Assign the whole pair by its first quotient, before shifting.
            while (t >= upper) {
                dyadic_abs += bin.absolute();
                bin = {};
                upper *= 2;
            }
            const auto first = bands.hit(t, sign), second = bands.hit(t+u, -sign);
            hit_abs += first.absolute();
            hit_abs += second.absolute();
            Bounds diff = first;
            diff += second;
            sum += diff;
            bin += diff;
            pair_abs += diff.absolute();
            ++pairs;
        }
        dyadic_abs += bin.absolute();
        paired += sum;
        width_abs += sum.absolute();
        if (t < m) {
            const auto last = bands.hit(t, sign);
            edge += last;
            edge_abs += last.absolute();
            hit_abs += last.absolute();
            ++edges;
        }
        return sum;
    }

    void print(int m, int x, int widths) const {
        std::cout << m << ',' << x << ',' << widths << ',' << pairs << ',' << edges;
        Bounds total = paired;
        total += edge;
        for (auto b : {total, hit_abs, paired, pair_abs, width_abs, edge, edge_abs, prefix_abs, dyadic_abs})
            b.print();
        std::cout << '\n';
    }
};

// Compare the hit iterator with a direct quotient loop on a small square.
// Use both signs, shifts including zero, empty widths and odd hit counts.
void self_test() {
    constexpr int m = 31, n = m*m, start = 2;
    const Bands bands(m, start);
    for (int t = start; t < m; ++t) {
        i128 lo = 0;
        int primes = 0;
        for (int j = n/(t+1)+1; j <= n/t; ++j) {
            lo -= unit;
            int p = 2;
            while (p*p <= j && j%p) ++p;
            if (p*p > j) {
                ++primes;
                lo += row_log(j);
            }
        }
        require(bands.low[t] == lo && bands.count[t] == primes, "small band mismatch");
    }
    for (int u = 1; u <= m+1; ++u) for (int x = 0; x <= 2*u; ++x) {
        const int c = x%2 ? 7 : -5;
        Step s;
        s.add(bands, start, m, x, u, c);
        Bounds direct, cost, diff, dyadic;
        std::array<Bounds, 8> bins{};
        int hits = 0;
        for (int t = start; t < m; ++t) if ((t+x)%u == 0) {
            const int v = (t+x)/u%2 ? c : -c;
            auto b = bands.hit(t, v);
            direct += b;
            cost += b.absolute();
            ++hits;
            if ((t-start)/u%2 == 0 && t+u < m) {
                b += bands.hit(t+u, -v);
                diff += b.absolute();
                bins[31-__builtin_clz(t/start)] += b;
            }
        }
        for (const auto& b : bins) dyadic += b.absolute();
        require(s.pairs == hits/2 && s.edges == hits%2 &&
                s.paired.lo+s.edge.lo == direct.lo && s.paired.hi+s.edge.hi == direct.hi &&
                s.hit_abs.lo == cost.lo && s.hit_abs.hi == cost.hi &&
                s.dyadic_abs.lo == dyadic.lo && s.dyadic_abs.hi == dyadic.hi &&
                s.pair_abs.lo == diff.lo && s.pair_abs.hi == diff.hi, "small pair mismatch");
    }
}

#ifndef UPPER_SPAN
void run(int m, int steps) {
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
    int widths = 0, mass = 0;
    for (int h:coeff) if (h) {
        ++widths;
        mass += std::abs(h);
    }
    // Each width uses every row at most once per step. Fewer than
    // 3*2^37 rows times coefficient mass below 2^21 and row errors
    // below 2^63 in internal units fit signed 128-bit arithmetic.
    require(mass < (1<<21) && steps <= 3, "unexpected accumulation size");
    Bands bands(m, start);
    std::vector<Bounds> prefix(coeff.size());
    for (int x = 1; x <= steps; ++x) {
        Step s;
        for (int u = 1; u <= 2*a*r; ++u) if (coeff[u]) {
            prefix[u] += s.add(bands, start, m, x, u, coeff[u]);
            s.prefix_abs += prefix[u].absolute();
        }
        s.print(m, x, widths);
        std::cout.flush();
    }
}
#endif
} // namespace

#ifndef UPPER_SPAN
int main() try {
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    mix_log::init_table();
    self_test();
    std::cout << "m,x,widths,pairs,edges,signed_lo,signed_hi,hit_abs_lo,hit_abs_hi,"
                 "paired_lo,paired_hi,pair_abs_lo,pair_abs_hi,width_abs_lo,width_abs_hi,"
                 "edge_lo,edge_hi,edge_abs_lo,edge_abs_hi,prefix_abs_lo,prefix_abs_hi,"
                 "dyadic_abs_lo,dyadic_abs_hi\n";
    run(69694507, 3);
    run(87931248, 1);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
#endif
