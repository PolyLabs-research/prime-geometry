// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv mix_control.cpp -o /tmp/mix-control
// /tmp/mix-control            # m, prime count through V, nonzero G rows
// /tmp/mix-control --signed   # also estimate G in billionths (floating point)
// Each line is space-separated. No input from the main scanner is used.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

namespace {
using i64 = std::int64_t;

// Count primes without enumerating the rows. Store the surviving counts
// for 1..r and floor(x/i), 1<=i<=r. At stage p, each composite with
// least prime p is p times an earlier survivor >= p. Update in decreasing
// argument order so the smaller counts are still from the previous stage.
i64 prime_count(i64 x) {
    int r = 0;
    while (i64(r+1)*(r+1) <= x) ++r;
    std::vector<i64> small(r+1), large(r+1);
    for (int i = 1; i <= r; ++i) {
        small[i] = i-1;
        large[i] = x/i-1;
    }
    for (i64 p = 2; p <= r; ++p) if (small[p] != small[p-1]) {
        const i64 prior = small[p-1], last = std::min<i64>(r, x/p/p);
        for (i64 i = 1; i <= last; ++i)
            large[i] -= (i*p <= r ? large[i*p] : small[x/(i*p)])-prior;
        for (i64 i = r; i >= p*p; --i)
            small[i] -= small[i/p]-prior;
    }
    return large[1];
}

// Optional independent check. Sieve all integers in each surviving
// interval, using long-double logarithms and compensated summation.
// This is a numerical estimate, separate from the integer enclosures.
struct ErrorSum {
    std::vector<int> primes;
    long double sum = 0, correction = 0;

    explicit ErrorSum(i64 top) {
        for (int p = 2; i64(p)*p <= top; ++p) {
            bool prime = true;
            for (int q:primes) {
                if (q*q > p) break;
                if (p%q == 0) { prime = false; break; }
            }
            if (prime) primes.push_back(p);
        }
    }
    void add(long double x) {
        const long double y = x-correction, next = sum+y;
        correction = (next-sum)-y;
        sum = next;
    }
    void interval(i64 lo, i64 hi, int sign) {
        constexpr int block = 1<<18;
        for (i64 first = lo; first <= hi; first += block) {
            const i64 end = std::min(hi, first+block-1);
            std::vector<char> composite(end-first+1);
            for (i64 p:primes) {
                if (p*p > end) break;
                const i64 start = std::max(p*p, ((first+p-1)/p)*p);
                for (i64 j = start; j <= end; j += p) composite[j-first] = 1;
            }
            add(-sign*(end-first+1));
            for (i64 j = first; j <= end; ++j) if (j >= 2 && !composite[j-first])
                add(sign*std::log(static_cast<long double>(j)));
        }
    }
};

void check(i64 m, int d, int e, int c, bool estimate) {
    const i64 u = m*m/(285*d), v = m*m/(285*e);
    ErrorSum error(estimate ? v : 0);
    i64 support = 0;
    for (i64 j = 1; j <= v;) {
        // Copy s covers j exactly when V/j < s <= U/j. Pair adjacent
        // copies. An odd number leaves the sign of the first copy.
        const i64 first = v/j+1, last = u/j;
        const i64 end = std::min(v/(first-1), u/last);
        if ((last-first+1)%2) {
            support += end-j+1;
            if (estimate) error.interval(j, end, first%2 ? -1 : 1);
        }
        j = end+1;
    }
    std::cout << m << ' ' << prime_count(v) << ' ' << support;
    if (estimate) std::cout << ' ' << std::llround(c*error.sum*1e9L);
    std::cout << std::endl;
}
} // namespace

int main(int argc, char** argv) {
    if (argc > 2 || (argc == 2 && std::string_view(argv[1]) != "--signed")) {
        std::cerr << "usage: mix-control [--signed]\n";
        return 1;
    }
    // Read off Q=285 and the (m,d,e,c) data from front-examples.csv.
    check(69694507, 285, 286, -1, argc == 2);
    check(87931248, 320, 321, -32, argc == 2);
    return !std::cout.good();
}
