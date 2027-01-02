# Would the single-endpoint bands alone suffice?

**Yes, provided one constant works throughout each chosen band.**
We can leave arbitrarily large gaps between the blocks we test.
The key is that each band covers a whole interval on the logarithmic
scale, with width proportional to its distance from the origin.

This is an analytic proof on paper. The [Lean criterion](analytic/DirectCriterion.lean)
covers all sufficiently large heights. We have no independent proof
of the required estimate even on the bands below.

## Statement

Use the [level notation](DIRECT-LEVELS.md). Consider an unbounded
sequence of powers of two $P$. In each block take **every** integer
$m$ with

$$
\frac23\le \frac{15(1+\lfloor\log m\rfloor)}{P}\le\frac{11}{15}.
$$

Throughout these bands $y=V$ once $P$ is large. The following
statements are equivalent.

1. The Riemann hypothesis holds.
2. There exist such a sequence and a common constant $C$ for which
   $|\theta(V)-V|\le C m\sqrt{\log m}$ throughout the bands.
3. There exist such a sequence and a common constant $C'$ for which
   $|T(V,D)|\le C' m\sqrt{\log m}$ throughout the bands, using the
   [signed sum and cutoff](DIRECT.md).

RH gives the second statement by the [all-height theorem](analytic/NestSharp.lean).
The second and third differ by an already bounded quantity, by
[the complete block estimate](analytic/DirectBound.lean) with $y=V$.
Finitely many initial blocks can always be discarded.

The [first crossing argument](DIRECT-LEVELS.md#a-window-with-only-one-prime-error)
turns the second statement into

$$
|\psi(e^u)-e^u|\ll u^2 e^{u/2}
\qquad (|u-T|\le\delta T), \tag{1}
$$

where $\delta=1/50$ and $T=7P/75$ tends to infinity along the chosen
sequence. Below $T$ denotes the centre of a window. We show that (1)
rules out every zeta zero strictly to the right of the critical line.

## Isolate a hypothetical zero

Put $G(u)=\psi(e^u)-e^u$ for $u\ge0$. Since $\Lambda(j)\le\log j$,
we have $|G(u)|\ll(1+u)e^u$ everywhere. For $\Re s>1$ we can
integrate the [absolutely convergent series for the logarithmic
derivative, equation 27.4.12](https://dlmf.nist.gov/27.4#E12) term by term to get

$$
F(s)=\int_0^\infty G(u)e^{-su}\,du
=-\frac{\zeta'(s)}{s\zeta(s)}-\frac1{s-1}.
$$

Indeed each $\Lambda(j)$ first occurs at $u=\log j$ and contributes
$\Lambda(j)j^{-s}/s$. By [meromorphic continuation and the simple
pole of zeta](https://dlmf.nist.gov/25.2), $F$ extends meromorphically
to $\Re s>0$ and the singularity at 1 cancels.

Suppose RH fails. By [symmetry of the zeros](https://dlmf.nist.gov/25.10)
there is a nontrivial zero $\rho=\beta+i\tau$ of multiplicity $r$
with $\beta>1/2$. Then $F$ has a simple pole of residue $-r/\rho$.
Set $a=\delta^2/64$. Choose $1/2<\sigma_0<\beta$ and $H$ with

$$
aH^2>2-\beta+a(2-\beta)^2+1
$$

so that the rectangle with real parts $\sigma_0,2$ and imaginary
parts $\tau-H,\tau+H$ has no poles on its boundary. There are
finitely many poles inside. For each other pole $\lambda$ include
one factor $(s-\lambda)/(\rho-\lambda)$ in a polynomial $B(s)$.
All the poles are simple, and $B(\rho)=1$. These choices remain
fixed while $T$ grows.

## Two evaluations of one integral

On the upward vertical line $\Re s=2$ form

$$
I_T=\frac1{2\pi i}\int_{2-i\infty}^{2+i\infty}
 F(s)B(s)\exp\!\left(T(s-\rho)+aT(s-\rho)^2\right)\,ds.
$$

**From the rectangle.** Shift the middle segment to $\Re s=\sigma_0$.
The real part of the exponent divided by $T$ at $s=\sigma+it$ is

$$
(\sigma-\beta)+a(\sigma-\beta)^2-a(t-\tau)^2.
$$

On the left it is at most $(\sigma_0-\beta)+a(\sigma_0-\beta)^2<0$.
The first two terms increase with $\sigma$ on the rectangle, so on
either horizontal side the expression is below $-1$. On the two
remaining tails of the original line $F$ is bounded by its defining
integral. The Gaussian there absorbs the fixed polynomial, with
exponential decay in $T$. Only the pole at $\rho$ remains. Hence

$$
I_T\ \longrightarrow\ -r/\rho\ne0. \tag{2}
$$

**From the real window.** Insert the Laplace integral for $F$ on
the original line. Absolute integrability follows from the global
bound on $G$ and the Gaussian decay on that line. With
$w=T-u$ and $z=s-\rho$, shift the inner Gaussian integral to
$\Re z=0$ for fixed $w$. The integrand in $z$ is now entire.
The Fourier transform of the Gaussian gives

$$
K_T(w)=\frac1{2\pi i}\int_{-i\infty}^{i\infty} e^{wz+aTz^2}\,dz
      =\frac{e^{-w^2/(4aT)}}{\sqrt{4\pi aT}}.
$$

Each power of $z$ corresponds to a derivative in $w$ at fixed $T$.
Thus

$$
I_T=\int_0^\infty G(u)e^{-\rho u}
       \left[B(\rho+\partial_w)K_T(w)\right]_{w=T-u}\,du.
$$

Differentiating the Gaussian bounds the bracket for $T\ge1$ by
$C_B(1+|u-T|/T)^{\deg B} K_T(T-u)$. Inside the window, (1) gives
$|G(u)|e^{-\beta u}\ll u^2 e^{-(\beta-1/2)u}$, which tends uniformly
to zero there. The Gaussian has integral one.

Outside the window write $h=|u-T|/T\ge\delta$. Then
$(1-\beta)u\le T(1+h)\le 2Th^2/\delta^2$. Combining the global bound
with the Gaussian gives the exponential factor

$$
\exp\!\left((1-\beta)u-\frac{(u-T)^2}{4aT}\right)
\le \exp(-14Th^2/\delta^2).
$$

After changing variables to $h$, the remaining factors grow at most
polynomially in $T$ and $1+h$. The integral over $h\ge\delta$ tends
to zero, for instance by extracting $e^{-7T}$ and retaining the
other half of the Gaussian. Consequently $I_T\to0$ along the sequence
of windows, contradicting (2).

The argument uses no control in the gaps beyond the elementary
growth bound. A single good reading per block would be a different
hypothesis. The proof needs control across a whole window.
