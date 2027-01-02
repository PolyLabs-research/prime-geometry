// g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp class_endpoint.cpp -o /tmp/class-endpoint
// /tmp/class-endpoint > /tmp/class-endpoint.csv
// Directly enclose E(V), alt(floor(m^2/u)) and the signed, weighted
// half-period for every active u >= Qe. Output units are billionths.
#define main common_half_entry
#include "common_half.cpp"
#undef main

namespace {
using namespace mix_log;

// For M = floor(m^2/u) <= V, the full alternating sum selects rows
// j with odd floor(M/j). Visit j <= sqrt(M) directly and then use
// disjoint quotient blocks (M/(q+1), M/q] for the remaining odd q.
i128 odd_rows(const Large& upper, const Small& lower, int u) {
    const int m = lower.m;
    const i64 M = i64(m)*m/u;
    const int s = Small::cut(M);
    i128 total = 0;
    for (int j = 1; j <= s; ++j)
        if ((M/j)%2) total += lower.first[j];
    // For M/q > m, u*q < m and floor(M/q) = floor(m^2/(u*q)).
    auto endpoint = [&](int q) {
        const i64 j = M/q;
        return j > m ? lower.prefix[m]+upper.suffix[u*q] : lower.prefix[std::max<i64>(s,j)];
    };
    const int last = M/(s+1);
    for (int q = 1; q <= last; q += 2) total += endpoint(q)-endpoint(q+1);
    return total;
}

void run_endpoint(int m) {
    const int a = 15*level(m), k = 5*level(m)-1;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    const int r = p/a, d = r+1, e = r+2, start = a*e;
    std::vector<int> b(e+1), coeff(2*a*r+1);
    auto w = weights(k,2*a);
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
    const i64 V = i64(m)*m/start;
    std::vector<int> active;
    i64 mass = 0;
    for (int u = start; u < int(coeff.size()); ++u) if (coeff[u]) {
        active.push_back(u);
        mass += std::abs(coeff[u]);
    }
    // Fewer than 2^37 rows of magnitude below 2^63 in fixed point.
    // Disjoint blocks and prefixes cost at most 2^100, even before
    // cancellation. Multiplying by the mass costs at most 21 more bits.
    require(!active.empty() && V < (i64(1)<<37) && mass < (1<<21), "unexpected endpoint range");
    const Large upper(start,m);
    const Small lower(m,start);
    const i128 theta = upper.suffix[start]+lower.prefix[m];
    const i128 radius = i128(upper.primes+lower.primes)*uncertainty;
    std::vector<i128> alt(coeff.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (int i = 0; i < int(active.size()); ++i) {
        const int u = active[i];
        alt[u] = odd_rows(upper,lower,u);
    }
    for (int u : active) {
        const i128 delta = theta-2*alt[u];
        if (u == active.front() || u == 131072 || u == active.back())
            require(delta == upper.sum(u)+lower.sum(u), "odd-block endpoint mismatch");
        // Every log rounds down. Both E and alt include each prime at
        // most once, and in E-2*alt its coefficient is exactly +1 or -1.
        const i128 half = coeff[u]*delta, spread = std::abs(coeff[u])*radius;
        std::cout << m << ',' << u << ',' << coeff[u] << ',' << V;
        Bounds{theta,theta+radius}.print();
        Bounds{alt[u],alt[u]+radius}.print();
        Bounds{half-spread,half+spread}.print();
        std::cout << '\n';
    }
    std::cout.flush();
}
} // namespace

int main() try {
    omp_set_num_threads(std::min(16,omp_get_max_threads()));
    mix_log::init_table();
    self_test();
    check_half();
    std::cout << "m,u,coeff,V,theta_lo,theta_hi,alt_lo,alt_hi,half_lo,half_hi\n";
    run_endpoint(69694507);
    run_endpoint(87931248);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
