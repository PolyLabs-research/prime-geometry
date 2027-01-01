#pragma once

// Exact denominator weights and integer enclosures shared by
// neighbour_scan.cpp and stretch_scan.cpp.
#include "scan_prefix.hpp"
#include <algorithm>

namespace neighbour_scan {
using namespace interval_scan;

constexpr int default_root = 65536;
constexpr int max_root = 131072;

// Up to this root, the square needs 64 bits but all row indices are
// below 2^28. For m <= 16384 use m²/15, and above that L >= 10.
inline int endpoint(int m, int q) {
    const i64 j = i64(m)*m/q;
    require(j < (1 << 28), "row index outside the log enclosure");
    return static_cast<int>(j);
}

inline int max_argument(int argc, char** argv, const char* msg) {
    require(argc <= 2, msg);
    if (argc == 1) return default_root;
    const std::string_view arg(argv[1]);
    int m = 0;
    const auto r = std::from_chars(arg.begin(), arg.end(), m);
    require(r.ec == std::errc{} && r.ptr == arg.end() && 4 <= m && m <= max_root, msg);
    return m;
}

inline int level(int m) {
    const i64 lo = log_lower(m);
    require(lo/scale == (lo+slack)/scale, "ambiguous overlap level");
    return 1 + static_cast<int>(lo/scale);
}

inline int mask(int q) {
    return 3*(q/4%2) - 2*(q/5%2) - q/3%2;
}

// Compute the coefficients by removing denominators 2 through k.
// Check the endpoint formula against the independent sum of scaled masks.
inline std::vector<i64> weights(int k, int last) {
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
inline Interval increment(const Prefix& e, int left, int right) {
    const i128 lo = i128(e.low[right])-e.low[left];
    return {lo, lo + slack*(e.count[right]-e.count[left])};
}
} // namespace neighbour_scan
