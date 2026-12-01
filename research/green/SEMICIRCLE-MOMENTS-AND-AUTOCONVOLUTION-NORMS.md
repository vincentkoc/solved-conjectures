# Four semicircle moments and the finite-exponent autoconvolution norm

Write $b=(\sqrt3-1)/2$. For every real $1<p<\infty$, the infimum $c(p)$ in Green 35 satisfies

$$c(p)\ \ge\ 2^{1/p-1}\exp\!\left((1-1/p)b^4\right).$$

The factor multiplying the support-volume bound is strictly greater than one. Its logarithm is exactly $(1-1/p)b^4$, where $b^4=0.01794919\ldots$. For $p=1.1$ this raises the lower bound from $0.9389309$ to $0.9404642$. The declarations **Green35NearOneNormGap.multiplicative_lower** and **Green35NearOneNormGap.strict_gain** use the pinned density predicate and infimum. The original lower-bound answer also asks for an improvement at $p=2$ or $p=\infty$. This estimate gives $0.71348\ldots$ at $p=2$ and covers finite exponents. The OMA lower-bound answer certifies $473/625$ at $p=2$. Its published witness takes value zero at other exponents. [Canonical problem](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/GreensOpenProblems/35.lean), [DeepMind issue](https://github.com/google-deepmind/formal-conjectures/issues/1591), [OMA lower-bound proof](https://github.com/lefttosolve2/open-math-agents/blob/e893cf4ad3431b938b36d012f481bc91bc94fc54/proofs/Green35.green_35.lower.lean), [second OMA submission](https://github.com/lefttosolve2/open-math-agents/pull/141626).

## Sharp semicircle moment inequality

Let $\mu$ be any probability measure on the closed right semicircle, parametrized by $\theta$, and write $\phi_k=\int e^{ik\theta}\,d\mu(\theta)$. Among $k=1,2,4$, some $|\phi_k|\ge b$. This bound is sharp even if the maximum includes $k=3$. For $u=\cos\theta$ the identity

$$6\sqrt3\cos\theta-5\cos(2\theta)+\cos(4\theta)-6
=8u(u-\sqrt3/2)^2(u+\sqrt3)$$

has a nonnegative right side. Integrating gives the claimed lower bound on one of $\operatorname{Re}\phi_1,-\operatorname{Re}\phi_2,\operatorname{Re}\phi_4$, hence on its complex modulus. The argument applies to asymmetric measures directly.

An attaining probability puts mass $\sqrt3/6$ at **each** of $\theta=-\pi/2,\pi/2$, and mass $1/2-\sqrt3/6$ at **each** of $\theta=-\pi/6,\pi/6$. Reflection pairs cancel the imaginary parts. The first four complex moments are exactly $(b,-b,0,b)$. This proves sharpness of the four-mode inequality. The extremizer here is an atomic measure. The autoconvolution estimate below concerns integrable densities. See **Green35SemicircleFourierWitness.witness** and **Green35SemicircleExtremizer.profile**.

## From a Fourier coefficient to an $L^p$ bound

Map an input $x\in[0,1]$ to $\pi(x-1/2)$. Centering changes a Fourier coefficient by a factor of modulus one. For a unit-interval density $f$, put $g=f*f$. Its support lies in $[0,2]$, its integral is one, and at one frequency $t=\pi k$ with $k\in\{1,2,4\}$, its characteristic function has modulus at least $b^2$. This uses the complex Fourier transform of the literal real convolution. [Green's original question](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.35).

More generally, let $a\ge0$ be a lower bound on that modulus for any probability density $g$ supported on $[0,2]$, at any positive integral frequency $k$ in these units. Take a phase so that $V(x)=\cos(\pi kx+\varphi)$ has $g$-mean equal to the modulus. For $q=p/(p-1)$ and $s=2a$, Jensen and Hölder give

$$e^{sa/q}\le\int g(x)e^{sV(x)/q}\,dx
\le\|g\|_p\left(\int_0^2 e^{sV(x)}\,dx\right)^{1/q}.$$

The integral on the right is at most $2e^{s^2/4}$. To see this, average over four quarter-period shifts. Their exponential terms sum to $2\cosh(s\cos z)+2\cosh(s\sin z)$. Termwise comparison of the cosh series gives $\cosh(su)\le1+u^2(\cosh s-1)$ for $u^2\le1$. The sum is thus at most $2(1+\cosh s)=4\cosh^2(s/2)\le4e^{s^2/4}$. Every shift has the same integral because $[0,2]$ contains an integral number of periods. Rearranging gives $\|g\|_p\ge\exp((1-1/p)(a^2-\log2))$. Taking $a=b^2$ and the infimum over $f$ gives the stated bound. **Green35NearOneNormGap.density_bound** also applies to laws other than self-convolutions.

Martin and O'Bryant use Fourier analysis for a lower bound on the supremum of autoconvolutions. White gives much stronger numerical bounds on the $L^2$ infimum. The comparison here concerns low Fourier modes and a uniform bound on the full interval of finite exponents, including $p$ arbitrarily close to one. [Martin and O'Bryant](https://arxiv.org/abs/0807.5121), [White](https://www.cambridge.org/core/journals/canadian-mathematical-bulletin/article/an-optimal-l2-autoconvolution-inequality/8D109D51F271CC78EBDA2C99FB35612D).

An OMA proof uses a cosine polynomial on the semicircle to constrain centered moments of a unit-interval density and combines a 32-mode certificate with an endpoint estimate. Another proposed answer specializes to exponent two. The four-mode statement above computes the exact minimax value for arbitrary semicircle probabilities, exhibits the four attaining atoms, and gives a strict gain for all finite exponents greater than one. [OMA semicircle input and endpoint certificate](https://github.com/lefttosolve2/open-math-agents/pull/135570), [OMA exponent-two comparison](https://github.com/lefttosolve2/open-math-agents/pull/141626).

## Verification

With the notebook runner available at `$runner`, run the following command in the pinned Formal Conjectures checkout.

```sh
lake env python3 "$runner" Green35NearOneNormGap
```

Lean 4.33.1 independently built and kernel-replayed all eight notebook modules. The development and replay objects agreed on 46 named axiom reports. They used only `propext`, `Classical.choice` and `Quot.sound`. The pinned comparison checked the exact density predicate, norm infimum and lower-benchmark disjunction. Its dependency inventory covered 282 upstream sources and 1,410 object components. The independent log has SHA-256 `ede61b6209c0f5ff3b29811ca1555011173c41bb107850a01f2ede2a729f8346`. Numerical checks recovered all four complex moments to $10^{-14}$ and checked the dual polynomial at 1,025 semicircle points.
