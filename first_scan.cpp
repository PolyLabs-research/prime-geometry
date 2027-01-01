// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv first_scan.cpp -o /tmp/first-scan
// /tmp/first-scan [maximum_m] > /tmp/first-pair.csv
//
// For n=m^2, compare the intervals (n/5,n/4] and (n/4,n/3].
// Output signed lower and upper bounds in billionths after dividing
// the contrast by m*log(m). Also enclose log(m) in billionths so the
// checker can restore the exact rounding term of the prime sums.
// The default scan takes about 1.1 GiB.
#include "scan_prefix.hpp"
#include <iostream>

using namespace interval_scan;

namespace {
// With positive denominator, division truncates towards zero. The sign
// of the remainder selects the correction to round outwards. Input
// contrasts combine at most six signed 64-bit terms, so multiplying
// by the scale takes fewer than 97 bits, well within signed i128.
i64 divide_outwards(i128 value, i128 den, bool up) {
    require(den > 0, "nonpositive normalizer");
    const i128 num = value * scale;
    const i128 rest = num % den;
    return checked64(num / den + (up ? int(rest > 0) : -int(rest < 0)));
}

void emit(Interval x, i128 den_lo, i128 den_hi) {
    // Increasing a positive denominator moves a quotient towards zero.
    const i64 lo = divide_outwards(x.lo, x.lo < 0 ? den_lo : den_hi, false);
    const i64 hi = divide_outwards(x.hi, x.hi < 0 ? den_hi : den_lo, true);
    require(lo <= hi, "invalid normalized interval");
    std::cout << ',' << lo << ',' << hi;
}

void scan(int max_m, Source source) {
    const Prefix e(max_m*max_m/3, source);
    for (int m = 2; m <= max_m; ++m) {
        const i128 l = log_lower(m);
        std::cout << source_name(source) << ',' << m;
        for (const int w : {1, 2})
            emit(contrast(e, m*m, 1, w), m*l, m*(l+slack));
        std::cout << ',' << checked64(l) << ',' << checked64(l+slack) << '\n';
    }
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    const char* usage = "usage: first_scan [maximum_m in 4..16384]";
    const int m = maximum_m(argc, argv, usage);
    std::cout << "source,m,equal_lo,equal_hi,tilted_lo,tilted_hi,log_lo,log_hi\n";
    for (const Source source : {Source::staircase, Source::primes, Source::theta})
        scan(m, source);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
