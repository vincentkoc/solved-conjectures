# Height bounds in Euler sums of powers

Suppose positive integers satisfy $\sum_{i=1}^{n}a_i^k=b^k$, with $1<n<k$ and $k>5$. For all exponents $k=2^r$ or $k=3\cdot 2^r$, the height satisfies $2b>2^{k-r}$. For any $k$ with $k+1$ prime, $(k+1)^k<2b^{k/2}$. These restrictions apply to every choice of the original bases, including those with common factors. Euler’s assertion $k\le n$ for exponents above five remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/EulerSumOfPowers.lean) · [Height bounds on the original equation](EulerPowerOriginal.lean)

## Prime-dependent bounds

Write $v_p(k)$ for the exponent of $p$ in $k$. Whenever $k>5$ is even and $1<n<2^{v_2(k)+2}$, every solution satisfies $2^{k-v_2(k)}<2b$. In particular, for at most seven terms one obtains $2^k<2kb$ for every even $k>5$. For an odd prime $p$ satisfying $p-1\mid k$, the condition $1<n<p^{v_p(k)+1}$ gives $p^{k-v_p(k)}<2b^{(p-1)/2}$. The inequalities in this paragraph allow $n\ge k$. [Binary bound](EulerPowerOddCount.lean) · [Odd-prime bound](EulerPowerPrimeHeight.lean)

Divide out any common powers of $p$ from the equation. For odd $p$ the $k$th powers of units are all one modulo $p^{v_p(k)+1}$, while nonunits give zero. The analogous modulus at two is $2^{v_2(k)+2}$ for even $k>5$. Below the stated modulus the count of unit summands determines exactly one distinguished summand. Call its base $u$ and the normalized right-hand base $v$. We have $0<u<v\le b$ and $u^k\equiv v^k\bmod p^k$. [Descent](EulerPowerPrimeDescent.lean) · [Counting units](EulerPowerUnitCount.lean)

At two, lifting the exponent yields $2^{k-v_2(k)}\mid v-u$ or $2^{k-v_2(k)}\mid v+u$. At an odd prime, put $s=(p-1)/2$. The lifted prime power divides $(v^s-u^s)(v^s+u^s)$. Since $p$ is odd and $v$ is a unit, at most one factor is divisible by $p$. The positive factor divisible by the full prime power is strictly smaller than $2b^s$. [Binary lifting](EulerPowerDyadicHeight.lean) · [Odd-prime lifting](EulerPowerOddPrime.lean)

Lander, Parkin and Selfridge study equal sums of like powers on both sides, including congruence restrictions. In the pinned source the known fourth- and fifth-power counterexamples have separate declarations. A merged two-summand subcase uses the exponent-three and exponent-four cases of Fermat’s Last Theorem, and its exponent-divisor reduction transfers the conjectured inequality to smaller exponents. The height bounds above retain the given exponent and summand count. [Lander–Parkin–Selfridge survey](https://doi.org/10.1090/S0025-5718-1967-0222008-0) · [Two-summand desk proof](https://github.com/lefttosolve2/open-math-agents/pull/39074) · [Exponent-divisor reduction](https://github.com/lefttosolve2/open-math-agents/pull/158382)

## Kernel replay

The independent build checked the pinned host and seven notebook modules and reproduced ten object parts. The fourteen embedded reports, all sixteen inventoried declarations (including one private declaration), and the six reports for this source comparison used only the standard axioms.

```lean
import EulerPowerOriginal

/-! Compare the prime height bounds with the positive summands and common exponent
of the pinned Euler conjecture. -/

set_option pp.fullNames true

open Finset EulerSumOfPowers

#check (@EulerSumOfPowers.eulers_sum_of_powers_conjecture :
  ∀ n k b : ℕ, 1<n → 5<k → ∀ a : Fin n → ℕ, (∀ i, 0<a i) → (∑ i, (a i)^k=b^k) → k≤n)

example (n k b : ℕ) (hn : 1<n) (hk : 5<k) (a : Fin n → ℕ) (ha : ∀ i, 0<a i)
    (hs : ∑ i, (a i)^k=b^k) (he : Even k) (h : n < 2^(padicValNat 2 k+2)) :
    2^(k-padicValNat 2 k) < 2*b := Height.original_dyadic a hn (by omega) he h ha hs

example (n k b : ℕ) (hn : 1<n) (hk : 5<k) (a : Fin n → ℕ) (ha : ∀ i, 0<a i)
    (hs : ∑ i, (a i)^k=b^k) (p : ℕ) (hp : p.Prime) (ho : Odd p) (hd : p-1∣k)
    (h : n<p^(padicValNat p k+1)) :
    p^(k-padicValNat p k) < 2*b^((p-1)/2) :=
  Height.original_odd_prime hp ho hn (by omega) hd h a ha hs

example (n k b : ℕ) (hn : 1<n) (hk : 5<k) (a : Fin n → ℕ) (ha : ∀ i, 0<a i)
    (hs : ∑ i, (a i)^k=b^k) (nr : n<k) (hp : (k+1).Prime) :
    (k+1)^k < 2*b^(k/2) := Height.prime_successor hn hk nr hp a ha hs

#print axioms EulerSumOfPowers.Height.normalized_exception
#print axioms EulerSumOfPowers.Height.original_dyadic
#print axioms EulerSumOfPowers.Height.original_odd_prime
#print axioms EulerSumOfPowers.Height.at_most_seven
#print axioms EulerSumOfPowers.Height.dyadic_exponents
#print axioms EulerSumOfPowers.Height.prime_successor
```
