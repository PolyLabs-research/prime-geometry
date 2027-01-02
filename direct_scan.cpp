// g++ -std=c++17 -O3 -Wall -Wextra direct_scan.cpp -o /tmp/direct-scan
// Numerical cross-check only. The formal bound is independent of floating point.
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <stdexcept>
#include <vector>
using I = std::int64_t;
using R = long double;
constexpr R gamma0 = 0.57721566490153286060651209008240243L;
struct Accumulator {
    R value = 0, lost = 0;
    void add(R x) {
        R corrected = x - lost, next = value + corrected;
        lost = (next - value) - corrected;
        value = next;
    }
};

// Independently compute theta(n) by removal of composites from log(n!).
// All arguments used for updates are either small or quotients of n.
struct Prefix { I count; R logs; };
Prefix prime_sum(I n) {
    const I s = std::sqrt((R)n);
    std::vector<Prefix> lo(s+1), hi(s+1);
    for (I i=1; i<=s; ++i) {
        lo[i] = {i-1,std::lgamma((R)i+1)};
        hi[i] = {n/i-1,std::lgamma((R)(n/i)+1)};
    }
    for (I p=2; p<=s; ++p) {
        if (lo[p].count == lo[p-1].count) continue;
        const R logp = std::log((R)p);
        const auto before = lo[p-1];
        auto remove = [&](Prefix& v, Prefix smaller) {
            I count = smaller.count - before.count;
            v.logs -= smaller.logs - before.logs + count*logp;
            v.count -= count;
        };
        for (I i=1; i<=std::min(s,n/(p*p)); ++i) {
            I j = i*p;
            remove(hi[i],j<=s ? hi[j] : lo[n/j]);
        }
        for (I v=s; v>=p*p; --v) remove(lo[v],lo[v/p]);
    }
    return hi[1];
}

struct Cut {
    int D;
    std::vector<int> M;
    explicit Cut(int d): D(d), M(D+1) {
        std::vector<std::int8_t> mu(D+1,1);
        std::vector<bool> composite(D+1);
        for (I p=2; p<=D; ++p) if (!composite[p]) {
            for (I i=p; i<=D; i+=p) { mu[i] *= -1; composite[i] = true; }
            for (I i=p*p; i<=D; i+=p*p) mu[i] = 0;
        }
        for (int i=1; i<=D; ++i) M[i] = M[i-1]+mu[i];
    }
    I prefix(I t) const {
        if (t<=D) return 0;
        I answer = -1;
        for (I l=1,r; l<=D; l=r+1) {
            I q=t/l;
            r=std::min<I>(D,t/q);
            answer += (M[r]-M[l-1])*q;
        }
        return answer;
    }
};

// Only used at q >= 1000. Euler-Maclaurin through order six.
R harmonic(I q, R logq) {
    R z = 1/(R)q;
    return logq + gamma0 + z/2 - z*z*(1.L/12-z*z*(1.L/120-z*z/252));
}
struct Estimate { I rows; R theta, tail; };

Estimate test(I m, I n, const Cut& c) {
    I J = n/(c.D+1);
    if (J < 1000 || J > 1000000) throw std::logic_error("unsupported size");
    Accumulator blocks, sumH, primes;
    for (int d=1; d<=c.D; ++d) {
        const int mu=c.M[d]-c.M[d-1];
        if (!mu) continue;
        I q=n/d;
        R H=harmonic(q,std::log((R)q));
        blocks.add(mu*(std::lgamma((R)q+1)-(R)n/d*H+(1+gamma0)*q));
        sumH.add(mu*H/d);
    }
    std::vector<bool> composite(J+1);
    for (I p=2; p<=J; ++p) if (!composite[p]) {
        for (I a=p*p; a<=J; a+=p) composite[a]=true;
        R logp=std::log((R)p);
        for (I j=p; j<=J; j*=p) primes.add(logp*c.prefix(n/j));
    }
    R area=n*(sumH.value-1)-(1+gamma0)*c.prefix(n);
    R tail=primes.value-area;
    auto theta=prime_sum(n);
    R powers=0;
    for (int e=2; (I(1)<<e)<=n; ++e) {
        I base=std::pow((R)n,1.L/e);
        auto fits=[&](I b) {
            I x=n;
            for (int i=0; i<e; ++i) x/=b;
            return x>0;
        };
        while (!fits(base)) --base;
        while (fits(base+1)) ++base;
        powers+=prime_sum(base).logs;
    }
    R error=theta.logs-n;
    R residual = error + powers + 1 + gamma0 + tail - blocks.value;
    if (!std::isfinite(residual) || std::abs(residual)>0.05L)
        throw std::runtime_error("independent estimates disagree");
    std::cout<<m<<','<<n<<','<<c.D<<','<<J<<','<<theta.count<<','<<error<<','<<powers
             <<','<<blocks.value<<','<<primes.value<<','<<area<<','<<tail<<','<<residual<<'\n';
    return {J,error,tail};
}
void run(I m, I b, I A) {
    R l=std::log((R)m);
    Cut c(std::ceil(m/std::sqrt(l)));
    auto y=test(m,m*m/b,c);
    auto v=b==A ? y : test(m,m*m/A,c);
    R unit=m*std::sqrt(l);
    std::cerr<<m<<"   comparison "<<(2*y.theta-v.theta)/unit<<"   tail "
             <<(2*y.tail-v.tail)/unit<<"   row limit "<<y.rows<<'\n';
}
int main() {
    std::cout<<std::fixed<<std::setprecision(8)
             <<"m,n,D,rows,pi,theta_error,powers,blocks,prime_sum,area,tail,residual\n";
    run(69694507,81510,81510);
    run(87931248,91485,91485);
    run(178490000,131072,133500);
}
