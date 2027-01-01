#pragma once

// Shared integer enclosures for the two large first-group scans.
#include "neighbour_common.hpp"
#include <array>
#include <string>

namespace mix_log {
using namespace neighbour_scan;

constexpr i64 unit = i64(1)<<58;
constexpr i64 log_two = 199786072581291494;
constexpr i64 uncertainty = 150;
constexpr int grid = 4096;
inline std::array<i64, grid> table;

// At z=1/3 the finite sum 2*unit*sum(z^i/i, i=1,3,...,41)
// is between log_two+0.68 and log_two+0.69, with tail at most
// 2*unit*9/(43*8*3^43) < 0.001. Hence log_two rounds down.
// Tabulate log(h/grid) on grid <= h < 2*grid by the same formula,
// z=(h-grid)/(h+grid). Each truncated power loses <= 9/8 units.
// Error from the 21 terms and tail is < 2*21*(9/8+1)+1 < 91.
inline void init_table() {
    for (int i = 0; i < grid; ++i) {
        const i64 b = 2*grid+i;
        i64 power = i128(unit)*i/b;
        for (int j = 1; j <= 41; j += 2) {
            table[i] += 2*(power/j);
            power = i128(power)*i*i/(b*b);
        }
    }
}

// For 2 <= x < 2^37, write log x = k log 2 + log(h/grid)
// + 2*atanh((x*grid - h*2^k)/(x*grid + h*2^k)). This last z
// is below 2^-13. Truncating z, z^2, z^3 loses < 1, 2, 2 units
// respectively. Tail <= 2*unit*2^-65/(5*(1-2^-26)) < 1.
// Total error < 36+91+2*(1+2/3+1)+1 < uncertainty.
inline i64 row_log(i64 x) {
    const int k = 63-__builtin_clzll(static_cast<unsigned long long>(x));
    const i64 y = x*grid, h = y>>k, base = h<<k;
    const i64 z = i128(unit)*(y-base)/(y+base);
    const i64 sq = (i128(z)*z)>>58, cube = (i128(sq)*z)>>58;
    return k*log_two+table[h-grid]+2*(z+cube/3);
}

inline std::string decimal(i128 x) {
    if (x<0) return "-"+decimal(-x);
    std::string s;
    do { s += char('0'+x%10); x/=10; } while (x);
    std::reverse(s.begin(), s.end());
    return s;
}

inline i128 down(i128 x) {
    const i128 rem = (x%unit)*scale;
    return (x/unit)*scale + rem/unit - (rem%unit<0);
}

} // namespace mix_log
