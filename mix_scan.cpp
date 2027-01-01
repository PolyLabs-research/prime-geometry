// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv -fopenmp mix_scan.cpp -o /tmp/mix-scan
// /tmp/mix-scan /tmp/mix-trace.csv > /tmp/mix.csv
// The first group below and including floor(N/(Qe)), at both front examples.
// Counts and absolute coefficient sums are integers. All interval endpoints
// enclose natural-log sums in billionths, rounded outwards.
#include "neighbour_common.hpp"
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <string>
using namespace neighbour_scan;

namespace {
constexpr i64 unit = i64(1)<<58;
constexpr i64 log_two = 199786072581291494;
constexpr i64 uncertainty = 150;
constexpr int grid = 4096;
std::array<i64, grid> table;

// At z=1/3 the finite sum 2*unit*sum(z^i/i, i=1,3,...,41)
// is between log_two+0.68 and log_two+0.69, with tail at most
// 2*unit*9/(43*8*3^43) < 0.001. Hence log_two rounds down.
// Tabulate log(h/grid) on grid <= h < 2*grid by the same formula,
// z=(h-grid)/(h+grid). Each truncated power loses <= 9/8 units.
// Error from the 21 terms and tail is < 2*21*(9/8+1)+1 < 91.
void init_table() {
    for (int i = 0; i < grid; ++i) {
        const i64 b = 2*grid+i;
        i64 power = i128(unit)*i/b;
        for (int j = 1; j <= 41; j += 2) {
            table[i] += 2*(power/j);
            power = i128(power)*i*i/(b*b);
        }
    }
}

// For 2 <= x < 2^37, write log x = k log 2 + log(h/grid)
// + 2*atanh((x*grid - h*2^k)/(x*grid + h*2^k)). This last z
// is below 2^-13. Truncating z, z^2, z^3 loses < 1, 2, 2 units
// respectively. Tail <= 2*unit*2^-65/(5*(1-2^-26)) < 1.
// Total error < 36+91+2*(1+2/3+1)+1 < uncertainty.
inline i64 row_log(i64 x) {
    const int k = 63-__builtin_clzll(static_cast<unsigned long long>(x));
    const i64 y = x*grid, h = y>>k, base = h<<k;
    const i64 z = i128(unit)*(y-base)/(y+base);
    const i64 sq = (i128(z)*z)>>58, cube = (i128(sq)*z)>>58;
    return k*log_two+table[h-grid]+2*(z+cube/3);
}

std::string decimal(i128 x) {
    if (x<0) return "-"+decimal(-x);
    std::string s;
    do { s += char('0'+x%10); x/=10; } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

i128 down(i128 x) {
    const i128 rem = (x%unit)*scale;
    return (x/unit)*scale + rem/unit - (rem%unit<0);
}

// Disjoint counts for the old coefficient a and the copy coefficient g.
// 'partial' reduces the magnitude of a while keeping its sign.
// 'reverse' changes that sign. Both exclude exact cancellation.
enum Kind { both_zero, a_only, g_only, reinforce, cancel, partial, reverse_sign };

Kind classify(int a, int g) {
    if (!a) return !g ? both_zero : g_only;
    if (!g) return a_only;
    if ((a>0) == (g>0)) return reinforce;
    if (a+g == 0) return cancel;
    return std::abs(a)>std::abs(g) ? partial : reverse_sign;
}

// Shift only the coefficient argument t. Keep the same row domain
// and the same centred error at every j.
constexpr std::array<int, 6> shifts = {1, 2, 3, 16, 256, 4096};
using Shifted = std::array<int, shifts.size()>;

struct Totals {
    i64 primes = 0, counts[7]{}, cost[3]{};
    i128 low[3]{}, high[3]{}, abs_low[3]{}, abs_high[3]{};

    i128 shift_low[shifts.size()]{}, shift_high[shifts.size()]{};

    // A quotient interval has constant coefficients. The centred increment
    // is -1 on nonprimes, log(p)-1 on primes. Only p=2 has log(p)<1,
    // and its quotient interval is a singleton.
    void add(int a, int g, const Shifted& shifted, i64 len, i64 count, i128 logs, bool two) {
        primes += count;
        counts[classify(a, g)] += len;
        const i128 lo = logs-i128(unit)*len, hi = lo+count*uncertainty;
        const i128 adjust = 2*i128(unit)*(len-count);
        const i128 alo = two ? -hi : lo+adjust, ahi = two ? -lo : hi+adjust;
        const int w[] = {a, g, a+g};
        for (int i = 0; i < 3; ++i) {
            cost[i] += len*std::abs(w[i]);
            low[i] += w[i]*(w[i]<0 ? hi : lo);
            high[i] += w[i]*(w[i]<0 ? lo : hi);
            abs_low[i] += std::abs(w[i])*alo;
            abs_high[i] += std::abs(w[i])*ahi;
        }
        for (unsigned i = 0; i < shifts.size(); ++i) {
            const int v = shifted[i];
            shift_low[i] += v*(v<0 ? hi : lo);
            shift_high[i] += v*(v<0 ? lo : hi);
        }
    }
    void merge(const Totals& x) {
        primes += x.primes;
        for (int i = 0; i < 7; ++i) counts[i] += x.counts[i];
        for (int i = 0; i < 3; ++i) {
            cost[i] += x.cost[i];
            low[i] += x.low[i]; high[i] += x.high[i];
            abs_low[i] += x.abs_low[i]; abs_high[i] += x.abs_high[i];
        }
        for (unsigned i = 0; i < shifts.size(); ++i) {
            shift_low[i] += x.shift_low[i];
            shift_high[i] += x.shift_high[i];
        }
    }
};

// Optional dense trace. Accumulate the jump at each offset, then take
// one prefix sum. Each row crosses at most 4096 integer boundaries.
// Both its cumulative jump and any unfinished boundary have absolute
// weight at most twice the multiplier bound. With the bound below
// 2^21 and total absolute row errors below 2^42, the scaled sums fit i128.
constexpr int span = shifts.back();
using Trace = std::array<i128, span+1>;

void scan(int m, std::ostream* trace = nullptr) {
    const int l = level(m), q0 = 15*l, k = 5*l-1;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    const int r = p/q0;
    constexpr int size = 1<<26;
    std::vector<std::int16_t> b(size);
    std::vector<std::pair<int, int>> terms, changes;
    int cost = 0;
    for (int i = 1; i <= r; ++i) {
        const int a = i == 1 ? 1 : -b[i];
        if (!a) continue;
        cost += std::abs(a);
        require(cost<=2000, "depth coefficient bound");
        terms.emplace_back(i, a);
        for (int j = i, z = a; j < size; j += i, z = -z) b[j] += z;
        require(b[i]==(i==1), "copy removal failed");
    }
    const int d = r+1, e = d+1;
    auto w = weights(k, 2*q0);
    require(b[d] && b[e] && w[q0] && q0*e <= (q0+1)*d, "unexpected front");
    const int c = -b[d]*w[q0];
    const i64 n = i64(m)*m, last = n/(q0*e);
    require(last>m && last<(i64(1)<<37), "invalid log domain");

    // The row multiplier is sum_q (w[q-1]-w[q])*B(floor(t/q)),
    // B(x)=sum_{h<=x} b[h], t=floor(N/j). The omitted h=1 terms
    // telescope to zero since t >= Qe >= 2Q. For t up to top compute
    // all changes at q*h before taking a cumulative sum.
    const int top = (trace ? 3*m : m)+span;
    std::vector<int> by_t(top+1);
    w[q0-1] = w[2*q0] = 0;
    int bound = std::abs(c);
    for (int q = q0; q <= 2*q0; ++q) {
        const int v = w[q-1]-w[q];
        if (!v) continue;
        bound += cost*std::abs(v);
        // At most 2^37 rows with weights below 2^21, log terms below
        // 2^63. Thus weighted sums fit signed i128, coefficient sums i64.
        require(bound<(1<<21), "multiplier bound");
        changes.emplace_back(q, v);
        for (int h = d; h <= top/q; ++h) by_t[q*h] += v*b[h];
    }
    for (int i = 1; i <= top; ++i) by_t[i] += by_t[i-1];
    // Sample the original sum over copies directly before replacing
    // b by its prefix. Only Q <= floor(t/h) < 2Q contributes.
    for (int t = q0*e; t <= top; t += 100003) {
        i64 check = 0;
        for (int h = std::max(d, t/(2*q0)+1); h <= t/q0; ++h)
            check -= b[h]*w[t/h];
        require(by_t[t]==check, "individual copies disagree");
    }
    for (int i = 1; i < size; ++i) b[i] += b[i-1];
    auto direct = [&](i64 t) {
        int a = 0;
        for (auto [q, v]:changes) {
            const i64 x = t/q;
            int prefix = 0;
            if (x < size) prefix = b[x];
            else for (auto [h, u]:terms) prefix += u*((x/h)%2);
            a += v*prefix;
        }
        return a;
    };
    for (int i = q0*e; i <= top; i += 997)
        require(by_t[i]==direct(i), "quotient table disagrees");
    require(by_t[q0*e-1]==c, "front coefficient mismatch");

    // Also test large quotients by summing the two endpoints of
    // each band separately, without using the prefix table or changes.
    for (int j = 1; j <= m; j*=2) {
        i64 check = 0;
        for (int q = q0; q < 2*q0; ++q) if (w[q]) {
            for (auto [h, u]:terms) {
                const i64 x = n/j/h;
                check += w[q]*u*((x/(q+1))%2-(x/q)%2);
            }
        }
        require(direct(n/j)==check, "band endpoints disagree");
    }

    int root = 0;
    while (i64(root+1)*(root+1) <= last) ++root;
    std::vector<bool> composite(root+1);
    std::vector<int> primes;
    for (int i = 3; i <= root; i += 2) if (!composite[i]) {
        primes.push_back(i);
        for (i64 j = i64(i)*i; j <= root; j += 2*i) composite[j] = true;
    }
    Trace deltas{};
    std::vector<int> edges;
    if (trace) {
        require(q0*d > span, "copy boundaries too close");
        for (int y = q0*e+1; y <= top; ++y)
            if (by_t[y] != by_t[y-1]) edges.push_back(y);
    }
    auto cross = [&](Trace& diff, i64 t, int w0, i128 error) {
        diff[0] += w0*error;
        if (t+span <= top) {
            for (auto it = std::upper_bound(edges.begin(), edges.end(), t);
                 it != edges.end() && *it <= t+span; ++it) {
                const int y = *it;
                diff[y-t] += (by_t[y]-by_t[y-1])*error;
            }
        } else {
            // The prefix at q changes by b[h] precisely at y=q*h.
            // Beyond the table, visit multiples of q*i directly.
            for (auto [q, v]:changes) {
                const i64 start = t/q, end = (t+span)/q;
                if (end < size) {
                    for (i64 h = start+1; h <= end; ++h) {
                        const int z = b[h]-b[h-1];
                        if (z) diff[h*q-t] += (v*z)*error;
                    }
                } else {
                    for (auto [i, u]:terms) {
                        const i64 k = start/i+1;
                        int z = k%2 ? v*u : -v*u;
                        for (i64 h = k*i; h <= end; h += i, z = -z)
                            diff[h*q-t] += z*error;
                    }
                }
            }
        }
        for (int width : {q0*d, q0*e}) {
            const i64 k = t/width+1, x = k*width-t;
            if (x <= span) diff[x] += ((width==q0*e)==bool(k%2) ? c : -c)*error;
        }
    };
    // Segmented odd-only sieve on (base, end]. Index i holds base+2i+1.
    // Split the block at quotient changes. On the upper side of m,
    // j and stop=floor(N/t) share a coefficient and so do all rows between.
    Totals total;
    constexpr int block = 1<<20;
    // The earliest rows exceed the prefix table and cost more. Split
    // the first block so that several workers can handle them together.
    std::vector<i64> cuts;
    for (i64 base = 0; base < last; base += base<block ? 8192 : block)
        cuts.push_back(base);
    cuts.push_back(last);
    #pragma omp parallel for schedule(dynamic,1)
    for (int index = 0; index < int(cuts.size())-1; ++index) {
        const i64 base = cuts[index], end = cuts[index+1];
        const int odds = (end-base+1)/2;
        std::vector<unsigned char> marked(odds);
        if (!base) marked[0] = 1;
        for (i64 v:primes) {
            if (v*v>end) break;
            i64 first = std::max(v*v, (base/v+1)*v);
            if (!(first&1)) first += v;
            for (int i = (first-base)/2; i < odds; i += v) marked[i] = 1;
        }
        Totals local;
        Trace diff{};
        for (i64 j = base+1; j <= end;) {
            const i64 t = n/j, stop = j <= m ? j : std::min(end, n/t);
            const int a = j <= m ? direct(t) : by_t[t];
            // The eligible s are floor(t/(Qe))+1 through floor(t/(Qd)).
            // Summing (-1)^s leaves a difference of two parity bits.
            auto copies = [&](i64 u) { return c*((u/(q0*e))%2-(u/(q0*d))%2); };
            const int g = copies(t);
            Shifted shifted;
            for (unsigned i = 0; i < shifts.size(); ++i) {
                const i64 u = t+shifts[i];
                shifted[i] = (j <= m ? direct(u) : by_t[u])+copies(u);
            }
            i64 count = (j == 2);
            i128 logs = count*log_two;
            for (i64 x = j|1; x <= stop; x += 2) if (!marked[(x-base)/2]) {
                logs += row_log(x);
                ++count;
            }
            local.add(a, g, shifted, stop-j+1, count, logs, j == 2);
            if (trace) cross(diff, t, a+g, logs-i128(unit)*(stop-j+1));
            j = stop+1;
        }
        #pragma omp critical
        {
            total.merge(local);
            if (trace) for (int x = 0; x <= span; ++x) deltas[x] += diff[x];
        }
    }
    if (trace) {
        // Use a common error envelope for every translated reading.
        // The log approximation at a prime costs at most uncertainty
        // units, and the multiplier is bounded independently of x.
        const i128 margin = i128(bound)*total.primes*uncertainty;
        i128 sum = 0;
        for (int x = 0; x <= span; ++x) {
            sum += deltas[x];
            *trace << m << ',' << x << ',' << decimal(down(sum-margin)) << ','
                   << decimal(-down(-sum-margin)) << '\n';
        }
        require(trace->good(), "trace write failed");
    }
    require(total.low[0]+total.low[1] <= total.low[2] &&
            total.high[2]<=total.high[0]+total.high[1], "signed bounds disagree");
    require(total.abs_high[2] <= total.abs_high[0]+total.abs_high[1],
            "absolute bound exceeds separate costs");
    std::cout<<m<<','<<q0<<','<<k<<','<<p<<','<<r<<','<<d<<','<<e<<','<<c
             <<','<<last<<','<<total.primes;
    i64 rows = 0;
    for (i64 x:total.counts) { rows += x; std::cout<<','<<x; }
    require(rows==last, "missing rows");
    for (int i = 0; i < 3; ++i)
        std::cout<<','<<total.cost[i]<<','<<decimal(down(total.low[i]))<<','
                 <<decimal(-down(-total.high[i]))<<','<<decimal(down(total.abs_low[i]))
                 <<','<<decimal(-down(-total.abs_high[i]));
    for (unsigned i = 0; i < shifts.size(); ++i)
        std::cout<<','<<decimal(down(total.shift_low[i]))<<','
                 <<decimal(-down(-total.shift_high[i]));
    std::cout<<std::endl;
}
} // namespace

int main(int argc, char** argv) try {
    require(argc <= 2, "usage: mix-scan [trace.csv]");
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    init_table();
    std::cout<<"m,a,k,p,r,d,e,c,rows,primes,both_zero,a_only,g_only,reinforce,cancel,partial,reverse";
    for (auto x:{"A","G","H2"})
        for (auto suffix:{"_weight","_lo","_hi","_abs_lo","_abs_hi"})
            std::cout<<','<<x<<suffix;
    for (int x:shifts) std::cout<<",T"<<x<<"_lo,T"<<x<<"_hi";
    std::cout<<std::endl;
    if (argc == 2) {
        std::ofstream trace(argv[1]);
        require(trace.good(), "trace open failed");
        trace << "m,x,lo,hi\n";
        scan(69694507, &trace);
        scan(87931248, &trace);
    } else {
        scan(69694507);
        scan(87931248);
    }
    require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
