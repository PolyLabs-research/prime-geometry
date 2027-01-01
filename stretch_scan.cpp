// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv stretch_scan.cpp -o /tmp/stretch-scan
// /tmp/stretch-scan [maximum_m] > /tmp/pg-stretch-pair.csv
//
// For each complete late group, split the density comparisons into
// maximal stretches of one strictly positive or strictly negative
// centred prefix. A zero prefix ends the stretch. Enclose the signed
// sum and the sums of absolute values before and after pairing
// consecutive stretch totals. All enclosures use billionths.
#include "neighbour_common.hpp"
#include <iostream>

using namespace neighbour_scan;

namespace {
// Signed integer division truncated towards zero needs a correction
// only for negative remainders at the lower endpoint and positive
// remainders at the upper endpoint.
Interval divide(Interval x, i64 d) {
    return {x.lo/d - (x.lo%d < 0), x.hi/d + (x.hi%d > 0)};
}

void add(Interval& x, Interval y) {
    x.lo += y.lo;
    x.hi += y.hi;
}

Interval magnitude(Interval x) {
    return {std::max<i128>(0, std::max(x.lo, -x.hi)), std::max(x.hi, -x.lo)};
}

Interval times(i64 c, Interval x) {
    return c < 0 ? Interval{c*x.hi, c*x.lo} : Interval{c*x.lo, c*x.hi};
}

void block(int m, int a, const Prefix& e, const std::vector<i64>& w,
           std::vector<int>& edge) {
    edge[0] = endpoint(m, a);
    i64 drift = 0;
    for (int i = 0; i < a; ++i) {
        edge[i+1] = endpoint(m, a+i+1);
        const int size = edge[i]-edge[i+1];
        require(size > 0, "empty band");
        drift += w[a+i]*size;
    }
    const int length = edge[0]-edge[a];
    // For late groups k >= 9. Thus length <= m²/a <= m sqrt(m/9) < 2^24.
    // |w| <= 3k² < 2^14. Thus |c| < 2^39, and |prefix| <= max|c|*length
    // fits i64. Each band increment is bounded by size*2^35 in billionths.
    // At an edge between stretches, both prefix magnitudes together equal
    // |c|*size. Even before division, edge products fit signed i128.
    i64 prefix = 0;
    int runs = 0;
    Interval part{0,0}, absolute{0,0}, signed_sum{0,0};
    Interval pending{0,0}, paired{0,0};
    for (int i = 0; i < a; ++i) {
        const auto error = increment(e, edge[i+1], edge[i]);
        const int size = edge[i]-edge[i+1];
        const i64 c = w[a+i]*length-drift;
        const i64 next = prefix+c*size;

        // Summation by parts inside each stretch. Work with prefix =
        // length * P_(q-1) and next = length * P_q, where q = a+i.
        // The terms sharing band q combine to c * (theta increment - size)
        // when both comparisons belong to the same stretch. At a boundary,
        // charge the two density terms to the ending and starting stretches
        // separately. The constant density 1 cancels in each comparison.
        if ((prefix < 0 && next < 0) || (prefix > 0 && next > 0)) {
            add(part, times(c, error));
        } else {
            if (prefix != 0) {
                add(part, divide(times(-prefix, error), size));
                add(signed_sum, part);
                add(absolute, magnitude(part));
                // Pair consecutive nonzero-prefix stretches in order.
                // A gap of zero prefixes never consumes a pairing slot.
                add(pending, part);
                if (++runs % 2 == 0) {
                    add(paired, magnitude(pending));
                    pending = {0,0};
                }
            }
            part = next == 0 ? Interval{0,0} : divide(times(next, error), size);
        }
        prefix = next;
    }
    require(prefix == 0, "nonzero final prefix");
    if (runs % 2) add(paired, magnitude(pending));
    paired = divide(paired, length);
    absolute = divide(absolute, length);
    signed_sum = divide(signed_sum, length);
    std::cout << m << ',' << a << ',' << runs << ','
              << checked64(absolute.lo) << ',' << checked64(absolute.hi) << ','
              << checked64(signed_sum.lo) << ',' << checked64(signed_sum.hi) << ','
              << log_lower(m) << ',' << checked64(paired.lo) << ','
              << checked64(paired.hi) << '\n';
}

template<typename F>
void visit(int max_m, F apply) {
    for (int m = 2; m <= max_m; ++m) {
        const int L = level(m), k = 5*L-1;
        for (int a = 15*L; 2*a <= m; a *= 2)
            if (i64(a)*a >= i64(k)*m) apply(m, a, k);
    }
}

void scan(int max_m) {
    int last = 0;
    visit(max_m, [&](int m, int a, int) {
        last = std::max(last, endpoint(m, a));
    });
    const Prefix e(last, Source::theta);
    std::vector<int> edge(max_m/2+1);
    std::vector<i64> w;
    int previous = 0;
    visit(max_m, [&](int m, int a, int k) {
        if (k != previous) {
            w = weights(k, max_m);
            previous = k;
        }
        block(m, a, e, w, edge);
    });
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
}
} // namespace

int main(int argc, char** argv) try {
    std::ios::sync_with_stdio(false);
    const int m = max_argument(argc, argv, "usage: stretch_scan [maximum_m in 4..131072]");
    std::cout << "m,a,runs,abs_lo,abs_hi,signed_lo,signed_hi,log_lo,pair_lo,pair_hi\n";
    scan(m);
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
