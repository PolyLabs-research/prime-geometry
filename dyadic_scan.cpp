// g++ -std=c++17 -O3 -ftrapv dyadic_scan.cpp -o /tmp/dyadic_scan
// /tmp/dyadic_scan [maximum_m] > /tmp/moment-blocks.csv
//
// For each source, one row per dyadic block R <= r < 2R, truncated at floor(m/4).
// The early flag tests R*log(m)^2 < m. The last two columns enclose
//   10^9 * sum_r r * pair(m^2,r)^2 / (m^2 * log(m)^2).
// All interval operations use integers. The default scan takes about 1.1 GiB.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace {
using i64 = std::int64_t;
using i128 = __int128;
constexpr int limit = 16384;
constexpr i64 scale = 1'000'000'000;
constexpr i64 slack = 100;

void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

i64 checked64(i128 x) {
    require(x >= std::numeric_limits<i64>::min() && x <= std::numeric_limits<i64>::max(),
            "integer out of range");
    return static_cast<i64>(x);
}

// For 1 <= x < 2^28, return L with L <= scale*log(x) <= L+100.
// Write x=2^k u, z=(u-1)/(u+1) in [0,1/3]. In scale units the exact
// sum 2*sum_{i=0..11} z^(2i+1)/(2i+1) has tail bounded by
// 2*scale / (25*3^25*(1-1/9)) < 1. At z=1/3 the partial sum times
// scale lies in (693147180.55,693147180.56) and the tail is <0.001,
// so 693147180 rounds scale*log(2) down with error <1.
// The recurrence for each scaled power loses <=1+(1/9)+(1/9)^2+...
// units, and division by the odd index loses <1 more. Hence total
// error <= k + 2*12*(9/8+1) + 1 < 100. Products use < 90 bits.
i64 log_lower(int x) {
    require(0 < x && x < (1 << 28), "log argument out of range");
    const int k = 31 - __builtin_clz(static_cast<unsigned>(x));
    const i64 a = x - (1 << k), b = x + (1 << k);
    const i64 aa = a*a, bb = b*b;
    i64 power = scale*a/b;
    i64 result = 693'147'180LL*k;
    for (int odd = 1; odd <= 23 && power != 0; odd += 2) {
        result += 2*(power/odd);
        power = static_cast<i64>((i128(power)*aa)/bb);
    }
    return result;
}

enum class Source { staircase, primes };

struct Prefix {
    std::vector<i64> low;
    std::vector<std::int32_t> count;

    Prefix(int last, Source source) : low(last+1), count(last+1) {
        const int top = source == Source::primes ? 2*last : 2*last-3;
        std::vector<bool> composite(top+1, false);
        for (int p = 2; p <= top; ++p) {
            if (composite[p]) continue;
            if (p <= top/p)
                for (int q = p*p; q <= top; q += p) composite[q] = true;
            const i64 logp = log_lower(p);
            auto add = [&](int row) {
                require(1 <= row && row <= last, "event outside prefix");
                low[row] = checked64(i128(low[row])+logp);
                ++count[row];
            };
            if (source == Source::primes) {
                // theta(j) and theta(2j) first include p at p and ceil(p/2).
                if (p <= last) add(p);
                add((p+1)/2);
                continue;
            }
            // PERIODS.md gives one event per increase of a prime
            // exponent in the LCM, including two copies at p=j=2.
            add(p == 2 ? 2 : (p+3)/2);
            for (i64 power = p; power <= last; power *= p) {
                add(static_cast<int>(power));
                const i64 odd = (p+1)*power/2;
                if (odd <= last) add(static_cast<int>(odd));
            }
        }
        // Each prime power <= last identifies one base and exponent.
        // Thus first events plus at most two per prime power give
        // < 4*last events. The prime-only case has at most 3*last.
        // Either count fits int32_t even in the final prefix.
        for (int j = 1; j <= last; ++j) {
            low[j] = checked64(i128(low[j]) + low[j-1] - 3*scale);
            count[j] += count[j-1];
        }
    }
};

// Enclose the absolute value before squaring. Subtract like prefixes
// to cancel shared rows exactly. Only events in the two bands contribute
// uncertainty, each in [0,slack] relative to its lower approximation.
struct Moment {
    i128 lo = 0, hi = 0;

    void add(const Prefix& e, int n, int r) {
        const int a = n/(4*r+1), b = n/(4*r), c = n/(4*r-1);
        const i128 x = 2*i128(e.low[b]) - e.low[a] - e.low[c];
        const i128 l = x - slack*(e.count[c]-e.count[b]);
        const i128 h = x + slack*(e.count[b]-e.count[a]);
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
    const char* label = source == Source::primes ? "primes" : "staircase";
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
    int m = limit;
    require(argc <= 2, usage);
    if (argc == 2) {
        const std::string_view arg(argv[1]);
        const auto result = std::from_chars(arg.begin(), arg.end(), m);
        require(result.ec == std::errc{} && result.ptr == arg.end() && 4 <= m && m <= limit, usage);
    }
    std::cout << "source,m,R,early,lo,hi\n";
    scan(m, Source::staircase);
    scan(m, Source::primes);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
