#pragma once

// Shared integer enclosures for the dyadic and first-pair scans.
#include <charconv>
#include <cstdint>
#include <limits>
#include <stdexcept>
#include <string_view>
#include <vector>

namespace interval_scan {
using i64 = std::int64_t;
using i128 = __int128;
constexpr int limit = 16384;
constexpr i64 scale = 1'000'000'000;
constexpr i64 slack = 100;

inline void require(bool ok, const char* why) {
    if (!ok) throw std::runtime_error(why);
}

inline i64 checked64(i128 x) {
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
inline i64 log_lower(int x) {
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

enum class Source { staircase, primes, theta };

inline const char* source_name(Source source) {
    switch (source) {
        case Source::staircase: return "staircase";
        case Source::primes: return "primes";
        case Source::theta: return "theta";
    }
    throw std::runtime_error("unknown source");
}

struct Prefix {
    std::vector<i64> low;
    std::vector<std::int32_t> count;

    Prefix(int last, Source source) : low(last+1), count(last+1) {
        const int top = source == Source::theta ? last :
                        source == Source::primes ? 2*last : 2*last-3;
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
            if (source == Source::theta) {
                add(p);
                continue;
            }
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
        // The one-scale case has at most last events. All three counts
        // fit int32_t even in the final prefix.
        const i64 slope = source == Source::theta ? 1 : 3;
        for (int j = 1; j <= last; ++j) {
            low[j] = checked64(i128(low[j]) + low[j-1] - slope*scale);
            count[j] += count[j-1];
        }
    }
};

struct Interval {
    i128 lo, hi;
};

// Weight the first increment by w and subtract the second. The shared
// prefix through a cancels. Each remaining log event adds uncertainty
// in [0,slack] with the sign and multiplicity of its own band.
inline Interval contrast(const Prefix& e, int n, int r, int w) {
    const int a = n/(4*r+1), b = n/(4*r), c = n/(4*r-1);
    const i128 x = w*(i128(e.low[b])-e.low[a]) - (i128(e.low[c])-e.low[b]);
    return {x - slack*(e.count[c]-e.count[b]),
            x + w*slack*(e.count[b]-e.count[a])};
}

inline int maximum_m(int argc, char** argv, const char* usage) {
    int m = limit;
    require(argc <= 2, usage);
    if (argc == 2) {
        const std::string_view arg(argv[1]);
        const auto result = std::from_chars(arg.begin(), arg.end(), m);
        require(result.ec == std::errc{} && result.ptr == arg.end() && 4 <= m && m <= limit, usage);
    }
    return m;
}
} // namespace interval_scan
