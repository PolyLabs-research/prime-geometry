// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv neighbour_scan.cpp -o /tmp/neighbour-scan
// /tmp/neighbour-scan [maximum_m] > /tmp/pg-neighbour-scan.csv
//
// Each block has a <= q < b with b = min(2a,m). Signed and gross are
// the weighted sum of centred band increments and the sum of their
// absolute values. Drift is the exact weighted integer length, and
// prime is the unweighted sum of prime logarithms across the block.
// Each pair of endpoints encloses its quantity in billionths.
#include "neighbour_common.hpp"
#include <iostream>

using namespace neighbour_scan;

namespace {
void block(int m, int a, int b, const Prefix& e, const std::vector<i64>& w) {
    const int top = endpoint(m, a), bottom = endpoint(m, b);
    Interval sum{0, 0}, gross{0, 0};
    i128 drift = 0;
    int right = top;
    for (int q = a; q < b; ++q) {
        const int left = endpoint(m, q+1);
        const auto band = increment(e, left, right);
        // Each weight has magnitude <= 3k^2, k <= 59. Each increment
        // takes < 66 bits and there are at most 2^17 bands. All totals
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
    const int m = max_argument(argc, argv, "usage: neighbour_scan [maximum_m in 4..131072]");
    std::cout << "m,a,b,signed_lo,signed_hi,gross_lo,gross_hi,drift,prime_lo,prime_hi,log_lo\n";
    scan(m);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
