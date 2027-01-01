// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp reversal_scan.cpp -o /tmp/reversal-scan
// /tmp/reversal-scan > /tmp/reversal.csv
// Boundary strips of the first reversal at the two heights in mix-examples.csv.
// A bin contains y_lo < y <= y_hi. Bin -1 covers all boundaries. Bin -2
// covers y >= m+x, i.e. exactly j <= m for the last unit step.
// All cost enclosures are in billionths. Rows and primes count multiplicity.
#include "mix_log.hpp"
#include <cstdlib>
#include <iostream>
#include <omp.h>

namespace {
using namespace mix_log;

struct Mass {
    i64 rows = 0, primes = 0;
    i128 logs = 0;
    void add(const Mass& b) {
        rows += b.rows;
        primes += b.primes;
        logs += b.logs;
    }
};

struct Cost {
    i128 lo = 0, hi = 0, abs_lo = 0, abs_hi = 0;
    void add(int jump, const Mass& z) {
        // For an interval crossing zero, use zero for its lower absolute bound.
        const i128 low = z.logs - z.rows*i128(unit), high = low + z.primes*uncertainty;
        const i128 a = jump*(jump < 0 ? high : low);
        const i128 b = jump*(jump < 0 ? low : high);
        lo += a;
        hi += b;
        abs_lo += std::max<i128>(0, std::max(a, -b));
        abs_hi += std::max(-a, b);
    }
    void merge(const Cost& z) {
        lo += z.lo;
        hi += z.hi;
        abs_lo += z.abs_lo;
        abs_hi += z.abs_hi;
    }
    void print() const {
        for (auto x : {down(lo), -down(-hi), down(abs_lo), -down(-abs_hi)})
            std::cout << ',' << decimal(x);
    }
};

struct Bin {
    i64 strips = 0, active = 0, rows = 0, active_rows = 0, primes = 0;
    Cost full, last;
    void add(int jump, const Mass& strip, const Mass& final) {
        ++strips;
        rows += strip.rows;
        if (!jump) return;
        ++active;
        active_rows += strip.rows;
        primes += strip.primes;
        full.add(jump, strip);
        last.add(jump, final);
    }
    void merge(const Bin& z) {
        strips += z.strips;
        active += z.active;
        rows += z.rows;
        active_rows += z.active_rows;
        primes += z.primes;
        full.merge(z.full);
        last.merge(z.last);
    }
    void print(int m, int x, int bin, i64 l, i64 h) const {
        std::cout << m << ',' << x << ',' << bin << ',' << l << ',' << h
                  << ',' << strips << ',' << active << ',' << rows << ',' << active_rows
                  << ',' << primes;
        full.print();
        last.print();
        std::cout << '\n';
    }
};

// At y=q*h the jump in the prefix B(floor(y/q)) is b_R(h). Moving
// the q+1 endpoint back one index gives the coefficient w[q-1]-w[q].
// The relocated copies add c at odd multiples of Qe and -c at odd
// multiples of Qd, with the opposite signs at even multiples.
void run(int m, int x) {
    const int q0 = 15*level(m), k = 5*level(m)-1;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    const int r = p/q0, d = r+1, e = r+2;
    const int start = q0*e, top = 2*m+x;
    const i64 n = i64(m)*m, last = n/start;
    require(1 <= x && x <= 3 && last > m && last < (i64(1)<<37), "unexpected parameters");

    constexpr int size = 1<<22;
    std::vector<std::int16_t> b(size);
    std::vector<std::pair<int, int>> terms, changes;
    int cost = 0;
    for (int i = 1; i <= r; ++i) {
        const int a = i == 1 ? 1 : -b[i];
        if (!a) continue;
        cost += std::abs(a);
        require(cost <= 2000, "depth coefficient bound");
        terms.emplace_back(i, a);
        for (int h = i, z = a; h < size; h += i, z = -z) b[h] += z;
    }
    auto w = weights(k, 2*q0);
    require(b[d] && b[e] && w[q0] && start <= (q0+1)*d && top/q0 < size,
            "unexpected front");
    const int c = -w[q0]*b[d];
    w[q0-1] = w[2*q0] = 0;
    std::vector<int> jumps(top+1);
    int bound = 2*std::abs(c);
    for (int q = q0; q <= 2*q0; ++q) {
        const int v = w[q-1]-w[q];
        if (!v) continue;
        bound += cost*std::abs(v);
        // Fewer than 3*2^37 row incidences, jumps below 2^21 and
        // scaled log terms below 2^63 fit signed 128-bit accumulation.
        require(bound < (1<<21), "jump bound");
        changes.emplace_back(q, v);
        for (int h = 1; h <= top/q; ++h) jumps[q*h] += v*b[h];
    }
    auto depth = [&](i64 h) {
        if (h < size) return int(b[h]);
        int sum = 0;
        for (auto [i, a]:terms) if (h%i == 0) sum += h/i%2 ? a : -a;
        return sum;
    };

    int root = 0;
    while (i64(root+1)*(root+1) <= last) ++root;
    std::vector<bool> composite(root+1);
    std::vector<int> primes;
    for (int i = 3; i <= root; i += 2) if (!composite[i]) {
        primes.push_back(i);
        for (i64 j = i64(i)*i; j <= root; j += 2*i) composite[j] = true;
    }
    constexpr int split = 40;
    std::array<Bin, split+1> bins{};
    require((i64(start)<<split) >= n+x, "too many bins");
    std::vector<i64> cuts;
    for (i64 base = 0; base < last; base += base < m ? (1<<14) : (1<<20))
        cuts.push_back(base);
    cuts.push_back(last);

    // Give each nonempty strip to the block containing its first row j.
    // Extend the sieve past the block to include the whole strip before
    // taking absolute values, even when it spans more than one block.
    #pragma omp parallel for schedule(dynamic,1)
    for (int idx = 0; idx < int(cuts.size())-1; ++idx) {
        const i64 base = cuts[idx], end = cuts[idx+1];
        const i64 upper = n/std::max<i64>(start, n/end+1-x);
        const int odds = (upper-base+1)/2;
        std::vector<unsigned char> marked(odds);
        if (!base) marked[0] = 1;
        for (i64 q:primes) {
            if (q*q > upper) break;
            i64 first = std::max(q*q, (base/q+1)*q);
            if (!(first&1)) first += q;
            for (int i = (first-base)/2; i < odds; i += q) marked[i] = 1;
        }
        auto mass = [&](i64 left, i64 right) {
            // Open left endpoint, closed right endpoint.
            Mass z{right-left, left < 2 && right >= 2, 0};
            z.logs = z.primes*log_two;
            for (i64 j = (left+1)|1; j <= right; j += 2) if (!marked[(j-base)/2]) {
                z.logs += row_log(j);
                ++z.primes;
            }
            return z;
        };
        std::array<Bin, split+1> local{};
        for (i64 j = base+1; j <= end;) {
            // j = floor(N/y)+1 iff t < y <= N/(j-1). Intersect with
            // y <= t+x to exclude the strips that contain no row.
            const i64 t = n/j;
            const int count = j == 1 ? x : std::min<i64>(x, n/(j-1)-t);
            int inc[4]{};
            if (t <= top-x) {
                for (int i = 1; i <= count; ++i) inc[i] = jumps[t+i];
            } else {
                // At most one multiple of any q lies in (t,t+x].
                for (auto [q, v]:changes) {
                    const i64 h = t/q+1, i = q*h-t;
                    if (i <= count) inc[i] += v*depth(h);
                }
            }
            for (int width : {q0*d, q0*e}) {
                const i64 h = t/width+1, i = h*width-t;
                if (i <= count) inc[i] += (width == q0*e ? c : -c)*(h%2 ? 1 : -1);
            }
            for (int i = 1; i <= count; ++i) {
                const i64 y = t+i;
                const i64 right = n/std::max<i64>(start, y-x);
                Mass strip{right-j+1, 0, 0}, final{};
                if (inc[i]) {
                    // The final step has exactly the quotient y-x.
                    const i64 pivot = n/std::max<i64>(start, y-x+1);
                    require(j-1 <= pivot && pivot <= right && right <= upper, "bad strip bounds");
                    final = mass(pivot, right);
                    strip = mass(j-1, pivot);
                    strip.add(final);
                }
                const int bin = 63-__builtin_clzll((y-1)/start);
                local[bin].add(inc[i], strip, final);
                if (y >= m+x) local[split].add(inc[i], strip, final);
            }
            j = j <= m ? j+1 : n/t+1;
        }
        #pragma omp critical
        for (int i = 0; i <= split; ++i) bins[i].merge(local[i]);
    }
    Bin all;
    for (int i = 0; (i64(start)<<i) < n+x; ++i) {
        const i64 low = i64(start)<<i;
        bins[i].print(m, x, i, low, std::min(2*low, n+x));
        all.merge(bins[i]);
    }
    require(all.rows == x*last, "strip incidence count");
    bins[split].print(m, x, -2, m+x-1, n+x);
    all.print(m, x, -1, start, n+x);
    std::cout.flush();
}
} // namespace

int main() try {
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    mix_log::init_table();
    std::cout << "m,x,bin,y_lo,y_hi,strips,active,rows,active_rows,primes,"
                 "signed_lo,signed_hi,absolute_lo,absolute_hi,last_lo,last_hi,last_abs_lo,last_abs_hi\n";
    run(69694507, 3);
    run(87931248, 1);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
