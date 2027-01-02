// g++ -std=c++17 -O3 -Wall -Wextra -ftrapv fold_scan.cpp -o /tmp/fold-scan
// /tmp/fold-scan < direct-scan.csv > /tmp/fold-scan.csv
// python3 fold_checks.py /tmp/fold-scan.csv --scanner /tmp/fold-scan
//
// Evaluate the LCM sum directly, then independently collect equal spacings
// for q = 2, 3 and 6. Only the signed block values use floating point.
#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
using R = long double;
constexpr R gamma0 = 0.57721566490153286060651209008240243L;

struct Sum {
    R value = 0, error = 0;
    void add(R v) {
        R y = v-error, t = value+y;
        error = (t-value)-y;
        value = t;
    }
};

struct Cell {
    R H, G;
};

struct Blocks {
    std::vector<Cell> cells{{0,0}};

    // G(i) = log(i!) - i H(i) + (1+gamma) i, accumulated by differences.
    void prepare(I n) {
        if (I(cells.size()) > n) return;
        Sum H,G;
        cells.resize(n+1);
        for (I i=1; i<=n; ++i) {
            G.add(std::log(R(i))-H.value+gamma0);
            H.add(1.L/i);
            cells[i] = {H.value,G.value};
        }
    }
    R operator()(I n, I d) const {
        I i = n/d;
        R fraction = R(n%d)/d;
        if (i<I(cells.size())) return cells[i].G-fraction*cells[i].H;
        // Only called above one million. Tail of Euler-Maclaurin is tiny
        // compared with rounding error. No interval guarantee is needed.
        R z = 1.L/i, H = std::log(R(i))+gamma0+z/2-z*z*(1.L/12-z*z/120);
        return (std::lgamma(R(i)+1)-i*H+(1+gamma0)*i)-fraction*H;
    }
};

std::vector<std::int8_t> moebius(int D) {
    std::vector<std::int8_t> mu(D+1,2);
    mu[1] = 1;
    std::vector<int> primes;
    for (I i=2; i<=D; ++i) {
        if (mu[i]==2) {
            mu[i] = -1;
            primes.push_back(int(i));
        }
        for (I p : primes) {
            if (i*p>D) break;
            if (i%p==0) { mu[i*p] = 0; break; }
            mu[i*p] = -mu[i];
        }
    }
    return mu;
}

void scan(I m, I n, int D, R psi_error, R expected, const Blocks& B,
          const std::vector<std::int8_t>& mu) {
    Sum blocks;
    std::array<Sum,3> raw, folded;
    std::array<I,3> count{};
    auto collect = [&](int i, R v) { folded[i].add(v); ++count[i]; };
    for (I d=1; d<=D; ++d) if (mu[d]) {
        blocks.add(mu[d]*B(n,d));
        // Do not omit small spacings. Their cancellation is part of the check.
        const I a = (d%2 ? 2 : 1), b = (d%3 ? 3 : 1);
        raw[0].add(mu[d]*B(n,a*d));
        raw[1].add(mu[d]*B(n,b*d));
        raw[2].add(mu[d]*B(n,a*b*d));

        if (d%2 && 2*d>D) collect(0,mu[d]*B(n,2*d));
        if (d%3 && 3*d>D) collect(1,mu[d]*B(n,3*d));
        // For (d,6)=1 the sum of mu(a) over a|6 with ad<=D is
        // +1 for d>D/2, -1 for D/6<d<=D/3, zero otherwise.
        if (d%2 && d%3) {
            if (2*d>D) collect(2,mu[d]*B(n,6*d));
            else if (6*d>D && 3*d<=D) collect(2,-mu[d]*B(n,6*d));
        }
    }
    R gap = 0;
    for (int i=0; i<3; ++i) {
        R error = std::abs(raw[i].value-folded[i].value);
        if (!std::isfinite(error)) throw std::runtime_error("nonfinite block sum");
        gap = std::max(gap,error);
    }
    R tail = blocks.value-(psi_error+1+gamma0);
    if (!std::isfinite(gap+tail+expected) || gap>0.001L || std::abs(tail-expected)>0.001L)
        throw std::runtime_error("signed sums disagree");
    R odd = tail-folded[0].value;
    std::cout << m << ',' << n << ',' << D << ',' << tail;
    for (auto s : folded) std::cout << ',' << s.value;
    std::cout << ',' << odd << ',' << odd-folded[1].value+folded[2].value;
    for (I c : count) std::cout << ',' << c;
    std::cout << ',' << std::scientific << gap << std::fixed << '\n';
}

int main() try {
    std::string line;
    if (!std::getline(std::cin,line) ||
        line.rfind("m,n,D,rows,pi,theta_error,powers,blocks,prime_sum,area,tail,",0)!=0)
        throw std::runtime_error("expected direct-scan.csv on standard input");
    std::cout << std::fixed << std::setprecision(10)
              << "m,n,D,tail,mult2,mult3,mult6,odd,coprime6,count2,count3,count6,max_gap\n";
    Blocks B;
    std::vector<std::int8_t> mu;
    while (std::getline(std::cin,line)) {
        std::replace(line.begin(),line.end(),',',' ');
        std::istringstream row(line);
        I m,n,J,pi;
        int D;
        R theta,powers,blocks,primes,area,tail;
        if (!(row>>m>>n>>D>>J>>pi>>theta>>powers>>blocks>>primes>>area>>tail) ||
            n<1 || n>1000000000000LL || D<1 || D>50000000 || J!=n/(D+1))
            throw std::runtime_error("invalid row or unsupported sample size");
        B.prepare(std::min<I>(n,1000000));
        if (int(mu.size())!=D+1) mu = moebius(D);
        scan(m,n,D,theta+powers,tail,B,mu);
    }
    std::cout.flush();
    if (!std::cout) throw std::runtime_error("CSV write failed");
    return 0;
} catch (const std::exception& e) {
    std::cerr << e.what() << '\n';
    return 1;
}
