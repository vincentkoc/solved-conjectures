# Simultaneous primitive orders for Lucas–Fibonacci prime-index divisors

Let \(U_n=F_n+L_{n+1}=2F_n+F_{n+2}\). For each prime \(p>11\), let \(N_p=p-(5/p)\), \(z_p\) be the Fibonacci rank of apparition and \(o_p\) be the order of the torus element with Dickson trace \(27/11\). The source and target both generate the torus exactly when \(z_p=o_p=N_p\). Every such \(p\) divides \(U_n\) at arbitrarily large prime indices \(n\). [Order criterion](HosoyaSimultaneousPrimitiveOrders.lean.in) · [Two torus elements](HosoyaPairedTorusOrders.lean) · [Prime indices](PrimeIndexDivisorSupport.md)

The explicit constant
\[
D=\frac{3871}{15457}\prod_{\ell\ {\rm odd\ prime}}
 \left(1-\frac{2\ell-1}{\ell^2(\ell-1)}\right)
\]
satisfies \(1/7<D<3/20\). **Unconditionally**, each strict upper bound on \(D\) eventually bounds the proportion of primes with both orders maximal. **Conditionally**, that relative natural density exists and equals \(D\). Under the same assumptions the density of all primes dividing some prime-index term is at least \(D\), and their proportion eventually exceeds \(1/7\). [Exact density and bounds](HosoyaSimultaneousPrimitiveOrders.lean.in) · [Rational enclosure](HosoyaPrimitivePairLowerBounds.lean)

The two hypotheses ask that, for a common fixed \(C\ge0\), each of the counts of primes \(11<p\le X\) with \(\ell\mid N_p/z_p\) or, respectively, \(\ell\mid N_p/o_p\) be at most \(CX/(\ell(\ell-1)\log X)+C\sqrt X(\log X)^2\). They apply at all sufficiently large \(X\) for every prime \(11<\ell\le\sqrt X/(\log X)^4\). The fixed-progression prime number theorem is discharged in the preceding joint law. The canonical question asks whether infinitely many primes are equal to a term \(U_n\), and it remains open. [Joint coindex law and hypotheses](JointCoindexDistribution.md) · [Pinned prime-value statement](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Arxiv/2211.10788/LucasFibonacciSumPrimes.lean) · [Original paper](https://arxiv.org/abs/2211.10788)

## Local factors

At an odd auxiliary prime \(\ell\), each coordinate loses maximality at \(\ell\) when its affine permutation fixes every root. This requires unit slope one and zero translation. The two losses have individual mass \(1/(\ell(\ell-1))\) and overlap \(1/(\ell^2(\ell-1))\). Their union has mass \(b_\ell=(2\ell-1)/(\ell^2(\ell-1))\). A nontrivial quadratic slope character has mean zero and equals one everywhere on that union. Its mean on the survivors is therefore \(-b_\ell\). [Affine count](HosoyaPrimitivePairLocalFactors.lean)

The two coindices are odd exactly when \(-1\) and \(11\) are both nonsquares modulo \(p\). Equivalently, \(-11\) is a square and \(-1\) is a nonsquare. In the joint law with all selected odd tests the latter sign contributes a factor of one half. The \(-11\) condition uses the product of the two slope characters at 5 and 11. For a finite bank containing both primes, the resulting factor relative to the product of its local survival rates is
\[
 \tfrac14\left(1+\frac{b_5b_{11}}{(1-b_5)(1-b_{11})}\right)
 =\frac{3871}{15457}.
\]
These character corrections follow the character-sum method for primitive-root densities. The calculation here uses the two traces in this particular quadratic torus. [Parity identities](HosoyaPrimitiveQuadraticParity.lean) · [Prime character average](HosoyaPrimitivePairSignMean.lean) · [Finite product](HosoyaPrimitivePairFiniteDensity.lean) · [Moree and Stevenhagen, higher-rank primitive-root densities](https://arxiv.org/abs/1203.4313) · [Prime divisors of the Lagarias sequence](https://jtnb.centre-mersenne.org/item/JTNB_2001__13_1_241_0/)

The sieve at the primes through \(m\) tests whether both coindices are coprime to \(m!\). Its finite Galois mass tends to the \((1,1)\) atom under the two short-range estimates. The exact finite mean and elementary convergence of the Euler product give the value of this atom. For the numerical enclosure, the kernel checks the product through 61 exactly. At every later integer \(k\), the local factor is at least \((k-2)(k+1)/((k-1)k)\). Those lower bounds telescope and leave a tail factor of at least \(60/62\). [Finite tests](HosoyaPrimitivePairPrimeScores.lean) · [Identification of the atom](HosoyaPrimitivePairConvergence.lean.in) · [Product convergence](HosoyaPrimitivePairEulerProduct.lean)

Among the 17,979 primes \(11<p\le200{,}000\), a separate Dickson order computation found 2,658 with both orders maximal and 5,012 with equal orders. The Euler product truncated at 200,000 gives approximately 0.1476069. The certified interval above uses the infinite product.

## Replay

Follow the [joint coindex replay](JointCoindexDistribution.md), including the fixed external source and object roots for the two analytic inputs. In the same snapshot, materialize `HosoyaPrimitivePairConvergence.lean.in` and `HosoyaSimultaneousPrimitiveOrders.lean.in` as the adjacent `.lean` files. Pass `HosoyaSimultaneousPrimitiveOrders` to the notebook runner from the pinned Formal Conjectures Lake environment.

Independent Lean 4.33.1 replay rebuilt and kernel-checked 352 notebook modules. All 283 recursively resolved upstream sources matched the pin. The comparison with the prime-value statement and all 68 named declarations passed on development and independent objects. The 1,252 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`. Eight reports were axiom-free.

Codex assisted with the formalization.
