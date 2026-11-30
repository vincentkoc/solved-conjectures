# Many almost-prime remainders in the Stern representation problem

For every prime $q\ge144(4^{1024})^2$, consider the positive integers $b$ with $4b^2\le q$. At least
\[
\frac{e^{-8}}{192}\,\frac{\sqrt q}{(1+\log q)^2}
\]
of them have a remainder $r=q-2b^2$ with at most 4,100 prime factors counted with multiplicity. Each of those remainders also satisfies $p^{4100}>q$ for every prime divisor $p$ of $r$. In particular $r\ge q/2$. The main Lean declaration is `SternPrime.QuadraticSieve.original_log_squared`. The lower bound is uniform in the prime $q$. [Count](SternQuadraticRemainderCount.lean) · [Witness predicate](SternAlmostPrimeWitnesses.lean)

A Stern prime is a prime with no representation $q=p+2b^2$ for any prime $p$ and positive $b$. For a Stern prime above the threshold, all the remainders counted here must therefore be composite. Whether there are finitely many Stern primes remains open. [Pinned definition and question](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SternPrime.lean) · [Left to Solve](https://lefttosolve.com/p/SternPrime.stern_primes_finite)

## Proof

Put $N=\lfloor\sqrt{\lfloor q/144\rfloor}\rfloor$. Sieve the values $q-72t^2$ for $0\le t<N$ and use $b=6t$. The primes 2 and 3 never divide a remainder. For each prime $p>3$, at most two residue classes of $t$ are forbidden. A finite Brun sieve over disjoint prime intervals produces a count with a main term proportional to $N$ times the product of the local survival densities. At a level $Z=4^{2^J}$ with $Z^{1024}\le N<Z^{2048}$ the main term absorbs the finite remainder and the discarded parameter $t=0$. The choice gives $q<Z^{4100}$. [Root bound](SternQuadraticRoots.lean) · [Finite sieve](SternSieveBlocks.lean) · [Error estimate](SternSievePopulation.lean) · [Level selection](SternParameterScale.lean)

The worst-case quadratic factor satisfies $1-2/p=(1-1/p)^2(1-1/(p-1)^2)$. The correction factors have product at least $1/2$ by telescoping over all integers from 3 upwards. The elementary inequalities $\sum_{p<k}(\log p)/p\le2\log k$ and $\zeta(1+1/\log k)\le1+\log k$ give $\prod_{p<k}(1-1/p)\ge e^{-4}/(1+\log k)$ for $k\ge2$. This yields the two powers of the logarithm uniformly, including primes $q$ with many splitting small primes. [Logarithmic weight](SternPrimeLogWeight.lean) · [Mertens bound](SternMertensProduct.lean) · [Quadratic product](SternQuadraticEulerProduct.lean)

The proof specializes the notebook’s finite Brun sieve and uses its Grimm zeta estimate. This is an application of classical sieve methods. Iwaniec’s theorem treats almost-prime values of a fixed quadratic polynomial. Johnston and Thomas treat a prime power with coefficient one and an almost-prime summand. In the Stern problem the square has coefficient two, the polynomial varies with $q$, and the parameter ranges over a prescribed initial interval. Existing OMA reductions isolate a prime-witness tail and verify or reduce finite and congruence cases. [Finite Brun sieve](../../arxiv/1104.1579/CunninghamBrunLowerSieve.lean) · [Zeta estimate](../grimm/GrimmPrimeHarmonic.lean) · [Iwaniec](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0047/PPN356556735_0047.pdf) · [Johnston and Thomas](https://arxiv.org/abs/2503.04045) · [Tail reduction](https://github.com/lefttosolve2/open-math-agents/pull/28690) · [Residue cases](https://github.com/lefttosolve2/open-math-agents/pull/145124) · [Finite verification](https://github.com/lefttosolve2/open-math-agents/pull/158714)

## Comparison with the pinned declaration

The following file checks the literal upstream type, transfers a prime remainder to the original predicate and derives finiteness under the precise additional prime-witness hypothesis. The unconditional sieve count uses no such hypothesis.

```lean
import SternQuadraticRemainderCount

namespace SternPrime.QuadraticSieve.Comparison

theorem original_statement :
    (type_of% SternPrime.stern_primes_finite) ↔
    {q : ℕ | q.Prime ∧ ¬ ∃ p b : ℕ, p.Prime ∧ 1≤b ∧ q=p+2*b^2}.Finite := Iff.rfl

theorem witness_prime {q b : ℕ} (hb : b ∈ witnesses q) (hp : (q-2*b^2).Prime) :
    SternPrime.HasPrimePlusTwiceSquare q := by
  classical
  change b ∈ (Finset.range _).filter _ at hb
  obtain ⟨_,pos,size,_,_⟩ := Finset.mem_filter.mp hb
  have le : 2*b^2≤q := (Nat.mul_le_mul_right _ (by decide : 2≤4)).trans size
  exact ⟨_,b,hp,pos,(Nat.sub_add_cancel le).symm⟩

theorem finiteness_of_prime_witness {T : ℕ}
    (h : ∀ q≥T, q.Prime → ∃ b∈witnesses q, (q-2*b^2).Prime) :
    (type_of% SternPrime.stern_primes_finite) := by
  apply (Finset.range T).finite_toSet.subset
  rintro q ⟨hq,hn⟩
  apply Finset.mem_range.mpr
  by_contra! large
  obtain ⟨b,hb,hp⟩ := h q large hq
  exact hn (witness_prime hb hp)

end SternPrime.QuadraticSieve.Comparison

#print axioms SternPrime.QuadraticSieve.Comparison.original_statement
#print axioms SternPrime.QuadraticSieve.Comparison.witness_prime
#print axioms SternPrime.QuadraticSieve.Comparison.finiteness_of_prime_witness
```

Independent replay on Lean 4.33.1 checked 21 fresh objects and 56 named axiom reports, including the comparison above. The reports contain only `propext`, `Classical.choice` and `Quot.sound`. Replay `SternQuadraticRemainderCount` with the [notebook runner](../../../scripts/replay-research) at the pinned revision.
