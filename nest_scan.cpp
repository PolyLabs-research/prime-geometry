// g++ -std=c++17 -O3 -march=native -Wall -Wextra -ftrapv -fopenmp nest_scan.cpp -o /tmp/nest-scan
// /tmp/nest-scan > /tmp/nest-samples.csv
//
// For the two heights of mix-examples.csv, take every band location
// Q <= p <= 2Q, all members at depths 6, 7 and 8 strictly below
// A = Qe, and the shared denominator A. Each distinct (m,b) occurs once.
// Output lo and hi enclose theta(n) - n in billionths at n = floor(m²/b).
#include "mix_log.hpp"
#include <iostream>
#include <map>
#include <omp.h>
#include <set>
#include <string_view>

namespace {
using namespace mix_log;

struct PrefixLog {
    i128 lower = 0;
    i64 primes = 0;
    void add(i64 p) {
        lower += row_log(p);
        ++primes;
    }
};

std::set<int> denominators(int m, int e) {
    const int Q = 15*level(m), A = Q*e;
    std::set<int> result{A};
    for (int p = Q; p <= 2*Q; ++p) {
        require(128*p < A && 512*p >= A, "unexpected terminal depths");
        for (int t = 6; t <= 8; ++t) if (p*(1<<t) < A) result.insert(p*(1<<t));
    }
    // The ranges at depths 6 and 7 have 2*Q+1 distinct members.
    // The first member at depth 8 is already counted at depth 7.
    require(result.size() == std::size_t(2*Q+2+(A-1)/256-Q), "unexpected endpoint count");
    return result;
}

// mix_log.hpp proves the 150-unit bound for p < 2^37. The same proof
// works through p < 2^39. The log(2) multiplier is at most 38 and
// 38+91+2*(1+2/3+1)+1 < 150. Both p*grid and base are below 2^51,
// the numerator for the correction fits in 109 bits and log(p)*2^58
// is below 28*2^58. Even charging every integer as a prime, summation
// takes fewer than 103 signed bits. down() splits off the integer part
// before rescaling the remainder to billionths.
void compute(std::map<i64, PrefixLog>& samples, int block) {
    const i64 last = samples.rbegin()->first;
    require(2 <= samples.begin()->first && last < (i64(1)<<39), "bad sieve range");
    int root = 0;
    while (i64(root+1)*(root+1) <= last) ++root;
    std::vector<bool> composite(root+1);
    std::vector<i64> divisors;
    for (i64 p = 3; p <= root; p += 2) if (!composite[p]) {
        divisors.push_back(p);
        for (i64 j = p*p; j <= root; j += 2*p) composite[j] = true;
    }
    // Split at every requested n. Count 2 separately, then sieve each
    // half-open block (a,b] of the union of both scans exactly once.
    std::vector<i64> cuts{2};
    for (const auto& s : samples) {
        while (cuts.back()+block < s.first) cuts.push_back(cuts.back()+block);
        if (cuts.back() < s.first) cuts.push_back(s.first);
    }
    std::vector<PrefixLog> parts(cuts.size());
    parts[0].add(2);
    #pragma omp parallel for schedule(dynamic, 4)
    for (int i = 1; i < int(cuts.size()); ++i) {
        const i64 a = cuts[i-1], b = cuts[i];
        const i64 first = (a+1)|1;
        const int odds = (b-first+2)/2;
        std::vector<unsigned char> marked(odds);
        for (i64 p : divisors) {
            if (p*p > b) break;
            i64 j = std::max(p*p, (a/p+1)*p);
            if (!(j&1)) j += p;
            for (int h = (j-first)/2; h < odds; h += p) marked[h] = 1;
        }
        PrefixLog part;
        for (int h = 0; h < odds; ++h) if (!marked[h]) part.add(first+2*h);
        parts[i] = part;
    }
    auto next = samples.begin();
    PrefixLog sum;
    for (std::size_t i = 0; i < cuts.size(); ++i) {
        sum.lower += parts[i].lower;
        sum.primes += parts[i].primes;
        if (next != samples.end() && cuts[i] == next->first) (next++)->second = sum;
    }
    require(next == samples.end(), "missed prefix");
}

void self_test() {
    std::map<i64, PrefixLog> test;
    for (int n = 2; n < 130; ++n) test[n];
    for (int n = 133; n < 10000; n += 61) test[n];
    compute(test, 17);
    PrefixLog sum;
    for (int p = 2; p <= test.rbegin()->first; ++p) {
        bool prime = true;
        for (int i = 2; i*i <= p; ++i) if (!(p%i)) prime = false;
        if (prime) sum.add(p);
        if (test.count(p))
            require(test.at(p).lower == sum.lower && test.at(p).primes == sum.primes,
                    "trial division mismatch");
    }
}
} // namespace

int main(int argc, char** argv) try {
    omp_set_num_threads(std::min(16, omp_get_max_threads()));
    mix_log::init_table();
    self_test();
    std::map<int,std::set<int>> examples;
    if (argc == 1) {
        examples = {{69694507,denominators(69694507,286)}, {87931248,denominators(87931248,321)}};
    } else if (argc == 2 && std::string_view(argv[1]) == "--selected") {
        // Independently verify the four endpoints used in direct_scan.cpp.
        examples = {{69694507,{81510}}, {87931248,{91485}}, {178490000,{131072,133500}}};
    } else {
        throw std::invalid_argument("expected no arguments or --selected");
    }
    std::map<i64, PrefixLog> samples;
    for (const auto& [m,points] : examples)
        for (int b : points) samples[i64(m)*m/b];
    compute(samples, 1<<20);
    std::cout << "m,b,n,primes,lo,hi\n";
    for (const auto& [m,points] : examples) {
        for (int b : points) {
            const i64 n = i64(m)*m/b;
            const auto& s = samples.at(n);
            const i128 low = s.lower-i128(n)*unit;
            const i128 high = low+s.primes*uncertainty;
            std::cout << m << ',' << b << ',' << n << ',' << s.primes << ','
                      << decimal(down(low)) << ',' << decimal(-down(-high)) << '\n';
        }
    }
    std::cout.flush();
    require(std::cout.good(), "CSV write failed");
    return 0;
} catch (const std::exception& ex) {
    std::cerr << ex.what() << '\n';
    return 1;
}
