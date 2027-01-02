// g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp common_small.cpp -o /tmp/common-small
// /tmp/common-small > /tmp/common-small.csv
// Independent check of the larger-row totals. Keep only j <= m in
// the method of mix_scan.cpp and output changes from shift zero.
#include "mix_log.hpp"
#include <cstdint>
#include <iostream>
#include <omp.h>

namespace {
using namespace mix_log;
constexpr int span = 4096;
using Trace = std::array<i128,span+1>;

void scan(int m) {
    const int l = level(m), a = 15*l, k = 5*l-1;
    const i64 n = i64(m)*m;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    const int r = p/a, d = r+1, e = r+2;
    // b[h] is the signed sum of the removal coefficients at h.
    constexpr int size = 1<<26;
    std::vector<std::int16_t> b(size);
    std::vector<std::pair<int,int>> terms, changes;
    int cost = 0;
    for (int i = 1; i <= r; ++i) {
        const int v = i == 1 ? 1 : -b[i];
        if (!v) continue;
        cost += std::abs(v);
        require(cost <= 2000, "unexpected removal mass");
        terms.emplace_back(i,v);
        for (int h = i, z = v; h < size; h += i, z = -z) b[h] += z;
    }
    auto w = weights(k,2*a);
    require(b[d] && b[e] && w[a] && a*e <= (a+1)*d && e <= 2*r, "unexpected front");
    const int c = -b[d]*w[a];
    int bound = 2*std::abs(c);
    w[a-1] = w[2*a] = 0;
    for (int q = a; q <= 2*a; ++q) if (w[q-1] != w[q]) {
        const int v = w[q-1]-w[q];
        changes.emplace_back(q,v);
        bound += cost*std::abs(v);
    }
    // Each signed sequence changes its prefix by at most one in a run.
    // The same bound holds for any single jump, even before merging.
    require(bound < (1<<21) && m < (1<<27), "unsafe sum size");
    std::vector<bool> prime(m+1,true);
    prime[0] = prime[1] = false;
    for (int i = 2; i*i <= m; ++i) if (prime[i])
        for (int j = i*i; j <= m; j += i) prime[j] = false;
    auto error = [&](int j) -> i64 { return (prime[j] ? row_log(j) : 0) - unit; };

    // For rows m/16 < j <= m, divide the quotient axis into tiles.
    // Merge all jumps at each position and keep only nonzero sums.
    constexpr int tile = 1<<18;
    const int top = 16*m;
    require((top+span)/a < size, "short coefficient table");
    Trace total{};
    #pragma omp parallel
    {
        Trace diff{};
        std::vector<int> jumps(tile+span);
        std::vector<std::pair<int,int>> edges;
        #pragma omp for schedule(dynamic,1)
        for (int base = m; base < top; base += tile) {
            const int stop = std::min(top,base+tile), last = stop+span-1;
            std::fill(jumps.begin(),jumps.end(),0);
            for (auto [q,v]:changes)
                for (int h = base/q+1; h <= last/q; ++h) jumps[q*h-base] += v*b[h];
            for (int u : {a*d,a*e})
                for (int h = base/u+1; h <= last/u; ++h)
                    jumps[u*h-base] += ((u==a*e)==bool(h%2) ? c : -c);
            edges.clear();
            for (int y = base+1; y <= last; ++y)
                if (jumps[y-base]) edges.emplace_back(y,jumps[y-base]);
            int hi = 0, lo = 0;
            // Descending rows give increasing t. Use just (t,t+span].
            for (int j = n/base; j > n/stop; --j) {
                const int t = n/j;
                const i64 z = error(j);
                while (lo < int(edges.size()) && edges[lo].first <= t) ++lo;
                while (hi < int(edges.size()) && edges[hi].first <= t+span) ++hi;
                for (int i = lo; i < hi; ++i)
                    diff[edges[i].first-t] += i128(z)*edges[i].second;
            }
        }

        // Sparser large quotients. Directly visit multiples of q in the
        // crossed interval, switching to q*i beyond the removal table.
        #pragma omp for schedule(dynamic,256)
        for (int j = 1; j <= n/top; ++j) {
            const i64 t = n/j, z = error(j);
            for (auto [q,v]:changes) {
                const i64 first = t/q+1, last = (t+span)/q;
                if (last < size) {
                    for (i64 h = first; h <= last; ++h)
                        if (b[h]) diff[q*h-t] += i128(z)*(v*b[h]);
                } else {
                    for (auto [i,g]:terms) {
                        const i64 f = t/(q*i)+1;
                        int weight = f%2 ? v*g : -v*g;
                        for (i64 h = f*i; h <= last; h += i, weight = -weight)
                            diff[q*h-t] += i128(z)*weight;
                    }
                }
            }
            for (int u : {a*d,a*e})
                for (i64 h = t/u+1; h <= (t+span)/u; ++h)
                    diff[u*h-t] += i128(z)*((u==a*e)==bool(h%2) ? c : -c);
        }
        #pragma omp critical
        for (int x = 1; x <= span; ++x) total[x] += diff[x];
    }
    // Row errors below 2^63, at most 2^27 rows and weight below 2^21
    // fit signed i128. Only primes have log enclosure uncertainty.
    const i128 radius = i128(bound)*std::count(prime.begin(),prime.end(),true)*uncertainty;
    i128 sum = 0;
    for (int x = 1; x <= span; ++x) {
        sum += total[x];
        std::cout << m << ',' << x << ',' << decimal(down(sum-radius))
                  << ',' << decimal(-down(-sum-radius)) << '\n';
    }
    std::cout.flush();
}
} // namespace

int main() try {
    omp_set_num_threads(std::min(16,omp_get_max_threads()));
    mix_log::init_table();
    std::cout << "m,x,small_lo,small_hi\n";
    scan(69694507);
    scan(87931248);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
