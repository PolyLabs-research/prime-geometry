// g++ -std=c++17 -O3 -ftrapv dyadic_scan.cpp -o /tmp/dyadic_scan
// /tmp/dyadic_scan [maximum_m] > /tmp/moment-blocks.csv
//
// For each source, one row per dyadic block R <= r < 2R, truncated at floor(m/4).
// The early flag tests R*log(m)^2 < m. The last two columns enclose
//   10^9 * sum_r r * pair(m^2,r)^2 / (m^2 * log(m)^2).
// All interval operations use integers. The default scan takes about 1.1 GiB.
#include "scan_prefix.hpp"
#include <algorithm>
#include <iostream>

using namespace interval_scan;

namespace {
// Enclose the absolute value before squaring.
struct Moment {
    i128 lo = 0, hi = 0;

    void add(const Prefix& e, int n, int r) {
        const auto [l, h] = contrast(e, n, r, 1);
        const i128 lower = std::max<i128>(0, std::max(l, -h));
        const i128 upper = std::max(h, -l);
        // With at most 4096 terms of weight <=4096, this check
        // bounds either total by 2^124, within signed 128-bit range.
        require(l <= h && lower <= upper && upper <= (i128(1)<<50),
                "band interval out of range");
        lo += r*lower*lower;
        hi += r*upper*upper;
    }
};

// Divide first so that only the remainder needs rescaling before
// division. The denominator is in [2^63, 2^95), so its remainder
// times scale is below 2^125 and its quotient times scale below 2^92.
i64 scaled_ratio(i128 value, i128 den, bool up) {
    require((i128(1)<<63) <= den && den < (i128(1)<<95), "invalid denominator");
    const i128 whole = value/den;
    const i128 rest = (value%den)*scale;
    return checked64(whole*scale + rest/den + (up && rest%den != 0));
}

void scan(int max_m, Source source) {
    // The largest endpoint is floor(m^2/3), always less than 2^27.
    const Prefix e(max_m*max_m/3, source);
    const char* label = source_name(source);
    for (int m = 4; m <= max_m; ++m) {
        const int n = m*m;
        const i128 l = log_lower(m), h = l+slack;
        for (int R = 1; R <= m/4; R *= 2) {
            const i128 cut = i128(m)*scale*scale;
            const bool early = R*h*h < cut;
            require(early || cut <= R*l*l, "ambiguous cutoff");
            Moment block;
            for (int r = R; r <= std::min(2*R-1, m/4); ++r) block.add(e,n,r);
            const i64 lo = scaled_ratio(block.lo, n*h*h, false);
            const i64 hi = scaled_ratio(block.hi, n*l*l, true);
            require(0 <= lo && lo <= hi, "invalid ratio interval");
            std::cout << label << ',' << m << ',' << R << ',' << early << ',' << lo << ',' << hi << '\n';
        }
    }
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    const char* usage = "usage: dyadic_scan [maximum_m in 4..16384]";
    const int m = maximum_m(argc, argv, usage);
    std::cout << "source,m,R,early,lo,hi\n";
    scan(m, Source::staircase);
    scan(m, Source::primes);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
