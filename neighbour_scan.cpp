// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv neighbour_scan.cpp -o /tmp/neighbour-scan
// /tmp/neighbour-scan [maximum_m] > /tmp/pg-neighbour-scan.csv
//
// Each block has a <= q < b with b = min(2a,m). Signed and gross are
// the weighted sum of centred band increments and the sum of their
// absolute values. Drift is the exact weighted integer length, and
// prime is the unweighted sum of prime logarithms across the block.
// Each pair of endpoints encloses its quantity in billionths.
#include "scan_prefix.hpp"
#include <algorithm>
#include <iostream>

using namespace interval_scan;

namespace {
constexpr int max_root = 65536;

// Up to this root, the square needs 64 bits but all row indices are
// below 2^28. For m <= 16384 use m²/15, and above that L >= 10.
int endpoint(int m, int q) {
    const i64 j = i64(m)*m/q;
    require(j < (1 << 28), "row index outside the log enclosure");
    return static_cast<int>(j);
}

int max_argument(int argc, char** argv) {
    const char* msg = "usage: neighbour_scan [maximum_m in 4..65536]";
    require(argc <= 2, msg);
    if (argc == 1) return max_root;
    const std::string_view arg(argv[1]);
    int m = 0;
    const auto r = std::from_chars(arg.begin(), arg.end(), m);
    require(r.ec == std::errc{} && r.ptr == arg.end() && 4 <= m && m <= max_root, msg);
    return m;
}

int level(int m) {
    const i64 lo = log_lower(m);
    require(lo/scale == (lo+slack)/scale, "ambiguous overlap level");
    return 1 + static_cast<int>(lo/scale);
}

int mask(int q) {
    return 3*(q/4%2) - 2*(q/5%2) - q/3%2;
}

// Compute the coefficients by removing denominators 2 through k.
// Check the endpoint formula against the independent sum of scaled masks.
std::vector<i64> weights(int k, int last) {
    const int size = std::max(k, last/3);
    std::vector<i64> a(k+1), b(size+1), w(last+1);
    i64 cost = 0;
    for (int r = 1; r <= k; ++r) {
        a[r] = r == 1 ? 1 : -b[r];
        cost += std::max(a[r], -a[r]);
        require(cost <= k*k, "removal cost exceeds bound");
        for (int d = r; d <= size; d += r)
            b[d] += d/r%2 ? a[r] : -a[r];
        require(b[r] == (r == 1 ? 1 : 0), "denominator removal failed");
    }
    for (int d = 1; d <= size; ++d) b[d] += b[d-1];
    for (int q = 0; q <= last; ++q) {
        w[q] = 3*b[q/4] - 2*b[q/5] - b[q/3];
        i64 check = 0;
        for (int r = 1; r <= k; ++r) check += a[r]*mask(q/r);
        require(w[q] == check, "inconsistent row weight");
    }
    return w;
}

// Prefix.low encloses theta(x) - x from below. Subtraction here
// cancels the common prefix before counting uncertain prime events.
Interval increment(const Prefix& e, int left, int right) {
    const i128 lo = i128(e.low[right])-e.low[left];
    return {lo, lo + slack*(e.count[right]-e.count[left])};
}

void block(int m, int a, int b, const Prefix& e, const std::vector<i64>& w) {
    const int top = endpoint(m, a), bottom = endpoint(m, b);
    Interval sum{0, 0}, gross{0, 0};
    i128 drift = 0;
    int right = top;
    for (int q = a; q < b; ++q) {
        const int left = endpoint(m, q+1);
        const auto band = increment(e, left, right);
        // Each weight has magnitude <= 3k^2, k <= 59. Each increment
        // takes < 66 bits and there are at most 2^16 bands. All totals
        // fit signed i128 and the CSV fields are checked before narrowing.
        const i128 lo = w[q]*(w[q] < 0 ? band.hi : band.lo);
        const i128 hi = w[q]*(w[q] < 0 ? band.lo : band.hi);
        sum.lo += lo;
        sum.hi += hi;
        gross.lo += std::max<i128>(0, std::max(lo, -hi));
        gross.hi += std::max(hi, -lo);
        drift += w[q]*(right-left);
        right = left;
    }
    const auto centred = increment(e, bottom, top);
    const i128 length = scale*(top-bottom);
    std::cout << m << ',' << a << ',' << b << ','
              << checked64(sum.lo) << ',' << checked64(sum.hi) << ','
              << checked64(gross.lo) << ',' << checked64(gross.hi) << ','
              << checked64(drift) << ',' << checked64(centred.lo+length) << ','
              << checked64(centred.hi+length) << ',' << log_lower(m) << '\n';
}

void scan(int max_m) {
    // The upper endpoint can fall when the level increases.
    int last = 0;
    for (int m = 2; m <= max_m; ++m) last = std::max(last, endpoint(m, 15*level(m)));
    const Prefix e(last, Source::theta);
    std::vector<i64> w;
    int previous = 0;
    for (int m = 2; m <= max_m; ++m) {
        const int L = level(m);
        if (m <= 15*L) continue;
        if (L != previous) {
            w = weights(5*L-1, max_m);
            previous = L;
        }
        for (int a = 15*L; a < m; a *= 2)
            block(m, a, std::min(2*a,m), e, w);
    }
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    const int m = max_argument(argc, argv);
    std::cout << "m,a,b,signed_lo,signed_hi,gross_lo,gross_hi,drift,prime_lo,prime_hi,log_lo\n";
    scan(m);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
