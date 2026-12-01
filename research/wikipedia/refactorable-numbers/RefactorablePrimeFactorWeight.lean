import RefactorableSimpleFactorBudget
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-! A multiplicative weight for counting roots with few prime divisors of exponent one. -/
namespace RefactorableNumber.SquareRootCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.vonMangoldt

noncomputable def factorWeight (z : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n=0 then 0 else z^(simpleFactors n).card,by simp⟩

theorem weight_apply (z : ℝ) {n : ℕ} (hn : n≠0) : factorWeight z n=z^(simpleFactors n).card := by
  simp [factorWeight,hn]

theorem simple_mul {m n : ℕ} (hm : m≠0) (hn : n≠0) (cop : m.Coprime n) :
    simpleFactors (m*n)=simpleFactors m ∪ simpleFactors n := by
  ext p
  have dis := cop.disjoint_primeFactors
  simp only [simpleFactors,mem_filter,mem_union,cop.primeFactors_mul,
    Nat.factorization_mul hm hn,Finsupp.add_apply]
  by_cases l : p∈m.primeFactors
  · have r : p∉n.primeFactors := fun h => disjoint_left.mp dis l h
    have zero : n.factorization p=0 := by simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using r
    simp [l,r,zero]
  · have zero : m.factorization p=0 := by simpa only [← Nat.support_factorization,Finsupp.notMem_support_iff] using l
    simp [l,zero]

theorem weight_mult (z : ℝ) : (factorWeight z).IsMultiplicative := by
  apply IsMultiplicative.iff_ne_zero.mpr
  refine ⟨by simp [weight_apply,simpleFactors],?_⟩
  intro m n hm hn cop
  have dis : Disjoint (simpleFactors m) (simpleFactors n) :=
    cop.disjoint_primeFactors.mono (filter_subset _ _) (filter_subset _ _)
  rw [weight_apply z (mul_ne_zero hm hn),weight_apply z hm,weight_apply z hn,
    simple_mul hm hn cop,card_union_of_disjoint dis,pow_add]

theorem weight_nonneg {z : ℝ} (hz : 0≤z) (n : ℕ) : 0≤factorWeight z n := by
  by_cases hn : n=0
  · simp [hn]
  · rw [weight_apply _ hn]
    positivity

theorem prime_power_removal {m p j : ℕ} (hm : 0 < m) (prime : p.Prime) :
    (simpleFactors m).card ≤ (simpleFactors (m*p^j)).card+1 := by
  have sub : simpleFactors m ⊆ insert p (simpleFactors (m*p^j)) := by
    intro q h
    by_cases eq : q=p
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨member,one⟩ := mem_filter.mp h
    apply mem_insert_of_mem
    have nzero : p^j≠0 := pow_ne_zero j prime.ne_zero
    have qp := Nat.prime_of_mem_primeFactors member
    have dz : (p^j).factorization q=0 := by
      rw [Nat.factorization_pow,Finsupp.smul_apply]
      simp [prime.factorization,Finsupp.single_eq_of_ne eq]
    apply mem_filter.mpr
    exact ⟨Nat.mem_primeFactors.mpr ⟨qp,dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors member) _,
      mul_ne_zero hm.ne' nzero⟩,by rw [Nat.factorization_mul hm.ne' nzero,Finsupp.add_apply,dz,one,add_zero]⟩
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem weight_remove {z : ℝ} (hz : 0≤z) (small : z≤1) {m d : ℕ} (hm : 0 < m)
    (power : IsPrimePow d) : z*factorWeight z (m*d) ≤ factorWeight z m := by
  obtain ⟨p,j,pr,_,rfl⟩ := (isPrimePow_nat_iff d).mp power
  rw [weight_apply _ (mul_ne_zero hm.ne' (pow_ne_zero _ pr.ne_zero)),weight_apply _ hm.ne',
    mul_comm z _,← pow_succ]
  exact pow_le_pow_of_le_one hz small (prime_power_removal hm pr)

#print axioms RefactorableNumber.SquareRootCount.weight_mult
#print axioms RefactorableNumber.SquareRootCount.prime_power_removal
#print axioms RefactorableNumber.SquareRootCount.weight_remove

end RefactorableNumber.SquareRootCount
