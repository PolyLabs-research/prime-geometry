// g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp common_half.cpp -o /tmp/common-half
// /tmp/common-half > /tmp/common-half.csv
// Sum the first u shifts at each width u on the ORIGINAL row domain.
// The sign at row j is (-1)^floor(m^2/(j*u)). Group merged widths by
// the exponent of 2 dividing u. The output unit is one billionth.
#define UPPER_SPAN
#include "upper_scan.cpp"
#include <cmath>

namespace {
using namespace mix_log;
constexpr int groups = 18;
i128 signed_at(i64 q, i128 v) { return q%2 ? -v : v; }

// For j > m, reuse the band sieve and store the total from quotient t
// through m-1. Changing sign at a multiple of u adds twice that suffix.
struct Large {
    std::vector<i128> suffix;
    int start, m;
    i64 primes = 0;
    Large(int start, int m) : start(start), m(m) {
        Bands bands(m,start);
        suffix.swap(bands.low);
        for (int t = m-1; t >= start; --t) {
            primes += bands.count[t];
            if (t+1 < m) suffix[t] += suffix[t+1];
        }
    }
    i128 sum(int u) const {
        i128 total = signed_at(start/u,suffix[start]);
        for (int q = start/u+1; q*u < m; ++q)
            total += 2*signed_at(q,suffix[q*u]);
        return total;
    }
};

// For j <= m put M = floor(m^2/u). Then floor(M/j) is the quotient
// deciding the sign. Visit rows through sqrt(M) directly. Beyond that
// cut the sign changes at quotient boundaries, so only O(sqrt(M))
// endpoints of the row prefix are needed, even when m is very large.
struct Small {
    std::vector<i128> prefix;
    std::vector<i64> first;
    int m;
    int primes = 0;
    Small(int m, int min_u) : prefix(m+1), m(m) {
        std::vector<bool> prime(m+1,true);
        prime[0] = prime[1] = false;
        for (int i = 2; i*i <= m; ++i) if (prime[i])
            for (int j = i*i; j <= m; j += i) prime[j] = false;
        first.resize(cut(i64(m)*m/min_u)+1);
        for (int j = 1; j <= m; ++j) {
            const i64 z = (prime[j] ? row_log(j) : 0)-unit;
            primes += prime[j];
            prefix[j] = prefix[j-1]+z;
            if (j < int(first.size())) first[j] = z;
        }
    }
    static int cut(i64 M) {
        i64 s = std::sqrt(double(M));
        while (s*s > M) --s;
        while ((s+1)*(s+1) <= M) ++s;
        return int(s);
    }
    i128 sum(int u) const {
        const i64 M = i64(m)*m/u;
        const int s = cut(M);
        i128 total = 0;
        for (int j = 1; j <= s; ++j) total += signed_at(M/j,first[j]);
        if (s == m) return total;
        const int lo = M/m, hi = M/(s+1);
        total += signed_at(lo,prefix[m])-signed_at(hi,prefix[s]);
        for (int q = lo+1; q <= hi; ++q)
            total += 2*signed_at(q,prefix[M/q]);
        return total;
    }
};

void check_half() {
    constexpr int m = 31, start = 2;
    const Small small(m,1);
    const Large large(start,m);
    const Bands bands(m,start);
    for (int u = 1; u <= m; ++u) {
        i128 a = 0, b = 0;
        for (int t = start; t < m; ++t) a += signed_at(t/u,bands.low[t]);
        for (int j = 1; j <= m; ++j)
            b += signed_at((m*m/j)/u,small.prefix[j]-small.prefix[j-1]);
        require(large.sum(u) == a && small.sum(u) == b, "half-period endpoint mismatch");
    }
}

void run_half(int m) {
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
    std::vector<int> active;
    i64 mass = 0;
    int balance = 0;
    for (int u = 1; u < int(coeff.size()); ++u) if (coeff[u]) {
        require(u >= a && u < (1<<groups), "unexpected width");
        active.push_back(u);
        mass += std::abs(coeff[u]);
        balance += coeff[u];
    }
    // At most 2^37 rows, row cost below 2^63, coefficient mass below
    // 2^21. Even the partial endpoint sums (each interior prefix used
    // twice with alternating signs) fit signed i128.
    require(mass < (1<<21) && !balance, "unexpected coefficient mass");
    const Large upper(start,m);
    const Small lower(m,a);
    std::vector<i128> large(coeff.size()), small(coeff.size());
    #pragma omp parallel for schedule(dynamic,1)
    for (int i = 0; i < int(active.size()); ++i) {
        const int u = active[i];
        large[u] = upper.sum(u);
        small[u] = lower.sum(u);
    }
    std::array<Bounds,groups> top{}, bottom{};
    for (int u:active) {
        const int g = __builtin_ctz(u), v = coeff[u];
        // Each prime log has absolute error <= uncertainty in 2^58 units.
        // Each row occurs once per width regardless of the prefix method.
        auto enclose = [v](i128 s, i64 primes) {
            const i128 radius = i128(std::abs(v))*primes*uncertainty;
            return Bounds{s*v-radius,s*v+radius};
        };
        top[g] += enclose(large[u],upper.primes);
        bottom[g] += enclose(small[u],lower.primes);
    }
    for (int g = 0; g < groups; ++g) {
        std::cout << m << ',' << g;
        top[g].print();
        bottom[g].print();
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
    std::cout << "m,k,large_lo,large_hi,small_lo,small_hi\n";
    run_half(69694507);
    run_half(87931248);
    mix_log::require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
