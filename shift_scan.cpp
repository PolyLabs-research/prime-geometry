// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv shift_scan.cpp -o /tmp/shift-scan
// /tmp/shift-scan > /tmp/shift.csv
// python3 shift_checks.py /tmp/shift.csv
//
// Verify the shift identity coefficient by coefficient before evaluating
// any linear form. The grid stores only distinct positive floor(m²/d)
// values up to the first band's endpoint. Log enclosures are in billionths.
#include "neighbour_common.hpp"
#include <iostream>

using namespace neighbour_scan;

namespace {
using Form = std::vector<i64>;
constexpr int roots[] = {2766, 9497, 65536, 99509, 103354, 131072};

// The alternating divisor convolution defining the removal weights.
Form removal(int k) {
    Form a(k+1), b(k+1);
    for (int r = 1; r <= k; ++r) {
        a[r] = r == 1 ? 1 : -b[r];
        for (int d = r; d <= k; d += r) b[d] += d/r%2 ? a[r] : -a[r];
        require(b[r] == (r == 1), "failed to remove denominator");
    }
    return a;
}

// Prefix of depthWeight(k,d) over d <= t. Each alternating progression
// contributes just when its number of terms is odd.
i64 prefix(const Form& a, int k, int t) {
    i64 sum = 0;
    for (int r = 1; r <= k; ++r) if (t/r%2) sum += a[r];
    return sum;
}

struct Grid {
    int m;
    i64 n;
    Form low;
    std::vector<int> count;

    int row(int i) const { return i <= m ? i : int(n/(2*m-i)); }
    int index(int y) const {
        const int i = y <= m ? y : 2*m-int(n/y);
        require(i > 0 && i < int(low.size()) && row(i) == y, "invalid endpoint");
        return i;
    }

    Grid(int root, const std::vector<bool>& composite)
        : m(root), n(i64(m)*m), low(2*m-15*level(m)+1), count(low.size()) {
        // For m <= 131072 here the largest row is 95,443,717. All log
        // prefixes fit i64 even if every row contributed log(2^28).
        int p = 2, events = 0;
        i64 logsum = 0;
        for (int i = 1; i < int(low.size()); ++i) {
            const int y = row(i);
            require(y < int(composite.size()), "sieve too small");
            for (; p <= y; ++p) if (!composite[p]) {
                ++events;
                logsum += log_lower(p);
            }
            count[i] = events;
            low[i] = logsum - scale*y;
        }
    }

    // An event at y is a coefficient of E(y). Summing those coefficients
    // downwards gives one signed weight on each disjoint row interval.
    Interval evaluate(const Form& f) const {
        i64 weight = 0;
        Interval sum{0, 0};
        for (int i = int(f.size())-1; i > 0; --i) {
            weight += f[i];
            if (!weight) continue;
            const i128 lo = i128(low[i])-low[i-1];
            const i128 hi = lo + slack*(count[i]-count[i-1]);
            sum.lo += weight*(weight > 0 ? lo : hi);
            sum.hi += weight*(weight > 0 ? hi : lo);
        }
        return sum;
    }
};

// Direct alternating sum over j. All terms of a constant-quotient run
// cancel in pairs and the sign of its first term determines the remainder.
void alternate(Form& f, const Grid& grid, int x, i64 multiplier) {
    for (int j = 1; j <= x;) {
        const int y = x/j, last = x/y;
        if ((last-j)%2 == 0) f[grid.index(y)] += j%2 ? multiplier : -multiplier;
        j = last+1;
    }
}

void block(const Grid& g, int a, int R, const Form& w, const Form& coeff) {
    // Here a <= 1440, k <= 59, R <= 15. Each endpoint has fewer than
    // 20,000 quotient runs. Even charging both endpoints for every r,
    // 2*a*R*20000 * (3*k²)*R² < 2^51 bounds the total event magnitude
    // on the alternating side. The shifted side also fits by the same
    // estimate using |prefix| <= R² and |c| <= 6*k². The products with
    // log increments, summed over disjoint rows, fit i128.
    Form original(g.low.size()), shifted(g.low.size()), residual(g.low.size());
    // Difference of adjacent weights gives the coefficient at each
    // endpoint. O(sqrt(x)) quotient runs suffice for x = floor(m²/q).
    for (int q = a; q <= 2*a; ++q) {
        const i64 c = (q == 2*a ? 0 : w[q]) - (q == a ? 0 : w[q-1]);
        if (!c) continue;
        const int x = int(g.n/q);
        original[g.index(x)] += c;
        i64 prior = prefix(coeff, R, R);
        require(prior == 1, "wrong initial prefix");
        for (int d = R+1; d <= x;) {
            const int y = x/d, last = x/y;
            const i64 next = prefix(coeff, R, last);
            shifted[g.index(y)] -= c*(next-prior);
            prior = next;
            d = last+1;
        }
    }
    // Independently use each band's two endpoints and the alternating
    // series at heights floor(m²/r), without the depthWeight prefix.
    for (int r = 1; r <= R; ++r) {
        const i64 height = g.n/r;
        for (int q = a; q < 2*a; ++q) if (coeff[r] && w[q]) {
            alternate(residual, g, int(height/q), coeff[r]*w[q]);
            alternate(residual, g, int(height/(q+1)), -coeff[r]*w[q]);
        }
    }
    int last = 0;
    for (int i = 1; i < int(original.size()); ++i) {
        require(original[i]-shifted[i] == residual[i], "coefficient mismatch");
        if (shifted[i]) last = g.row(i);
    }
    require(last <= g.n/(a*(R+1)), "support beyond limit");
    std::cout << g.m << ',' << a << ',' << R << ',' << last << ',' << log_lower(g.m);
    for (const Form* form : {&original, &shifted, &residual}) {
        const auto bounds = g.evaluate(*form);
        std::cout << ',' << checked64(bounds.lo) << ',' << checked64(bounds.hi);
    }
    std::cout << '\n';
}
} // namespace

int main() try {
    int top = 0;
    for (int m : roots) top = std::max(top, endpoint(m, 15*level(m)));
    std::vector<bool> composite(top+1, false);
    for (int p = 2; p <= top/p; ++p) if (!composite[p])
        for (int j = p*p; j <= top; j += p) composite[j] = true;
    std::cout << "m,a,r,last,log_lo,b_lo,b_hi,h_lo,h_hi,res_lo,res_hi\n";
    for (int m : roots) {
        const int L = level(m), k = 5*L-1;
        int limit = 0;
        while (limit < k*k*k && (limit+1)*(limit+1) <= k*m) ++limit;
        const auto coeff = removal(k), w = weights(k, 2*limit);
        i64 cost = 0;
        for (int r = 1; r <= k; ++r) cost += std::max(coeff[r], -coeff[r]);
        const Grid grid(m, composite);
        for (int a = 15*L; 2*a <= m && a < limit && i64(a)*k*k < m*cost; a *= 2) {
            const int R = limit/a;
            require(R >= 1 && R <= k, "unsupported example depth");
            block(grid, a, R, w, coeff);
        }
    }
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
