# Prime multipliers of consecutive colossally abundant numbers

For a set of primes of relative density one, each prime $p$ occurs as a ratio of consecutive colossally abundant numbers $m,pm$ with $p\nmid m$. For every integer $X\ge2$, the number $E(X)$ of primes $p\le X$ lacking such a pair satisfies $E(X)\log X\le8000\sqrt X$. For $X\ge100$, $E(X)/\pi(X)\le32000/\sqrt X$. The pairs use the pinned weak maximizer definition and the original order on integers. Whether **every pair** has a prime ratio remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ColossallyAbundantNumber.lean) · [Prime density](ColossalPrimeDensity.lean)

## First appearances and ties

For a prime $p>2$, take $\varepsilon_p=\log(1+1/p)/\log p$. This is the parameter where adding a first factor of $p$ preserves the value of $\sigma(n)/n^{1+\varepsilon}$. If no exponent increment at another prime ties at this parameter, there are precisely two positive maximizers. They are $m,pm$, with $p\nmid m$. The comparison of maximizing parameters excludes other colossally abundant numbers strictly between them. [First threshold](ColossalFirstThreshold.lean) · [Isolated transitions](ColossalIsolatedPrimeRatio.lean) · [Consecutiveness](ColossalCommonParameter.lean)

At a collision with the increment from exponent $j$ to $j+1$ at another prime $q$, one has $j\ge1$ and $q^{j+1}\le(j+1)(X+1)$ for $p\le X$. Each pair $(q,j)$ accounts for at most one $p$ since $\varepsilon_p$ decreases strictly with $p$. The $j=1$ contribution is at most $\pi(\lfloor\sqrt{2(X+1)}\rfloor)$. For $j\ge2$, write $L=2\lfloor\log_2(2(X+1))\rfloor+1$. All witnesses have $j<L$ and $q\le\lfloor(L(X+1))^{1/3}\rfloor$. Including the single possible exception at two gives an explicit finite count. Chebyshev estimates give the stated bound and the prime normalization. [Collision box](ColossalCollisionBox.lean) · [Finite exceptional count](ColossalPrimeExceptionCount.lean) · [Quantitative bound](ColossalExceptionalBound.lean)

Alaoglu and Erdős introduced the prime-ratio question. Erdős and Nicolas describe the threshold function and multiple maximizers in Proposition 4. Existing formal work covers the prime-or-semiprime ratio and the bound of four maximizers. This proof counts the possible missing **prime multipliers** through $X$ using first appearances. [Alaoglu–Erdős](https://users.renyi.hu/~p_erdos/1944-03.pdf) · [Erdős–Nicolas](https://www.numdam.org/article/BSMF_1975__103__65_0.pdf) · [Formal proof links](https://github.com/google-deepmind/formal-conjectures/pull/8368)

## Kernel replay

The independent build checked the pinned host and eleven notebook modules and reproduced fourteen object parts. The seventeen embedded reports, all fifty-nine inventoried declarations (including twelve private declarations), and the six reports for the pinned-source comparison used only the standard axioms.

```lean
import ColossalPrimeDensity

/-! Direct comparison with the pinned weak colossally abundant sequence and its prime-ratio question. -/

set_option pp.fullNames true

open Real Finset Filter ColossallyAbundantNumber
open scoped ArithmeticFunction.sigma Topology

example (n : ℕ) : IsColossallyAbundant n ↔
    1<n ∧ ∃ ε : ℝ, 0<ε ∧ ∀ k : ℕ, 1<k →
    (σ 1 k:ℝ)/(k:ℝ)^(1+ε) ≤ (σ 1 n:ℝ)/(n:ℝ)^(1+ε) := Iff.rfl

example (m n : ℕ) : AreConsecutiveColossallyAbundant m n ↔
    m<n ∧ IsColossallyAbundant m ∧ IsColossallyAbundant n ∧
    ∀ k : ℕ, m<k → k<n → ¬IsColossallyAbundant k := Iff.rfl

#check (@ColossallyAbundantNumber.alaoglu_erdos_colossally_abundant_prime_ratio_conjecture :
  ∀ m n : ℕ, AreConsecutiveColossallyAbundant m n → ∃ p : ℕ, p.Prime ∧ n=p*m)

noncomputable section
open Classical
local instance (p : ℕ) : Decidable (∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m)) :=
  Classical.propDecidable _

example (X : ℕ) : PrimeTransitions.realizedPrimes X =
    X.primesLE.filter (fun p => ∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m)) := rfl

example {X : ℕ} (hX : 2≤X) :
    (((X.primesLE.filter (fun p => ¬∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m))).card):ℝ) *
      log X ≤ 8000*√(X:ℝ) := PrimeTransitions.quantitative_exceptions hX

example : Tendsto (fun X : ℕ =>
    (((X.primesLE.filter (fun p => ∃ m : ℕ, ¬p ∣ m ∧ AreConsecutiveColossallyAbundant m (p*m))).card):ℝ) /
      (X.primeCounting:ℝ)) atTop (𝓝 1) := PrimeTransitions.realization_density

end

#print axioms ColossallyAbundantNumber.PrimeTransitions.realizes_prime
#print axioms ColossallyAbundantNumber.PrimeTransitions.tie_log_bound
#print axioms ColossallyAbundantNumber.PrimeTransitions.finite_exceptions
#print axioms ColossallyAbundantNumber.PrimeTransitions.quantitative_exceptions
#print axioms ColossallyAbundantNumber.PrimeTransitions.prime_normalized_bound
#print axioms ColossallyAbundantNumber.PrimeTransitions.realization_density
```
