// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv front_scan.cpp -o /tmp/front-scan
// /tmp/front-scan > /tmp/front.csv
// python3 front_checks.py /tmp/front.csv
//
// Sieve only the rows where the first surviving copy is alone.
// Round the final prime-log enclosure outwards to billionths.
#include "neighbour_common.hpp"
#include <iostream>

using namespace neighbour_scan;

namespace {
// The scanner in scan_prefix.hpp handles rows below 2^28. For the larger
// endpoints here use 64-bit rows, 128-bit products and 15 decimal places.
// z = (x - 2^k)/(x + 2^k) is in [0, 1/3). The tail from odd power 37
// contributes less than one scale unit. Rounding powers down loses at
// most 9/8 units each, division by the odd index loses < 1 more, and
// log(2) loses < 1 per doubling. front_checks.py checks the constants.
constexpr i64 unit = 1'000'000'000'000'000;
constexpr i64 uncertainty = 120;
constexpr i64 limit_row = i64(1) << 38;

i64 log_row(i64 x) {
    require(x > 0 && x < limit_row, "log argument outside checked range");
    const int k = 63 - __builtin_clzll(static_cast<unsigned long long>(x));
    const i64 t = i64(1) << k, a = x-t, b = x+t;
    const i128 aa = i128(a)*a, bb = i128(b)*b;
    // a < 2^37, b < 2^39, power < 2^50, so power*aa < 2^124.
    i64 power = i128(unit)*a/b;
    i64 result = k*693'147'180'559'945LL;
    for (int odd = 1; odd < 37 && power; odd += 2) {
        result += 2*(power/odd);
        power = power*aa/bb;
    }
    return result;
}

// Compute b_r by cancelling the coefficients of copies 2 through r.
std::vector<i64> depth_weights(int r) {
    std::vector<i64> b(2*r+1);
    for (int i = 1; i <= r; ++i) {
        const i64 a = i == 1 ? 1 : -b[i];
        for (int j = i; j <= 2*r; j += i) b[j] += j/i%2 ? a : -a;
        require(b[i] == (i == 1), "denominator elimination failed");
    }
    return b;
}

void scan(int m) {
    const int l = level(m), a = 15*l, k = 5*l-1;
    int p = 0;
    while (p < k*k*k && i64(p+1)*(p+1) <= i64(k)*m) ++p;
    require(a < p && 2*a <= m, "first group is not shifted");
    const int r = p/a;
    const auto b = depth_weights(r);
    int d = r+1;
    while (d <= 2*r && !b[d]) ++d;
    int e = d+1;
    while (e <= 2*r && !b[e]) ++e;
    const i64 w = weights(k, a)[a];
    require(e <= 2*r && a*e <= (a+1)*d && w != 0, "expected a single nonzero weight");

    const i64 n = i64(m)*m;
    const i64 first = n/(a*e)+1, last = n/(a*d);
    require(2 <= first && first <= last && last < limit_row, "bad row interval");

    // Generate base primes through floor(sqrt(last)), then mark each
    // block of the target interval independently. No earlier rows enter.
    int root = 0;
    while (i64(root+1)*(root+1) <= last) ++root;
    std::vector<bool> composite(root+1);
    std::vector<int> primes;
    for (int i = 2; i <= root; ++i) if (!composite[i]) {
        primes.push_back(i);
        for (i64 j = i64(i)*i; j <= root; j += i) composite[j] = true;
    }
    i64 count = 0;
    i128 lower = 0;
    constexpr int block = 1 << 20;
    for (i64 start = first; start <= last; start += block) {
        const i64 stop = std::min(start+block, last+1);
        std::vector<char> marked(stop-start);
        for (i64 q : primes) {
            const i64 head = std::max(q*q, ((start+q-1)/q)*q);
            for (i64 j = head; j < stop; j += q) marked[j-start] = 1;
        }
        for (i64 j = start; j < stop; ++j) if (!marked[j-start]) {
            lower += log_row(j);
            ++count;
        }
    }
    // Fewer than 2^38 terms, each below 2^55. All sums fit i128.
    constexpr i64 divisor = unit/scale;
    const i128 upper = lower+i128(count)*uncertainty;
    std::cout << m << ',' << a << ',' << k << ',' << p << ',' << r << ','
              << d << ',' << e << ',' << b[d] << ',' << b[e] << ',' << w << ','
              << first << ',' << last << ',' << count << ',' << log_lower(m) << ','
              << checked64(lower/divisor) << ',' << checked64((upper+divisor-1)/divisor) << '\n';
}
} // namespace

int main() try {
    std::cout << "m,a,k,p,r,d,e,b_d,b_e,w,first,last,primes,log_lo,theta_lo,theta_hi\n";
    scan(69'694'507);
    scan(87'931'248);
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
