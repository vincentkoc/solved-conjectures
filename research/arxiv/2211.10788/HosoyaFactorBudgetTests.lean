import HosoyaFiniteFactorBudget

/-! One bounded signed output fibre and a finite factor-budget certificate
classify the cofinal modular tests on a polynomial-indexed Hosoya orbit. -/
namespace Arxiv.«2211.10788».FactorBudget
open Polynomial Finset PrimeFibre CongruenceClosure ProgressionClosure RootObstruction
open scoped Classical
noncomputable section

def budgetTests (P : ℤ[X]) (r d E k : ℕ) (y : ℤ) : Prop :=
  ∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧
    signed ((r:ℤ)+d*P.eval (n:ℤ)) ≡ y [ZMOD M]

theorem budget_tests_iff_fibre (P : ℤ[X]) (r k : ℕ) {d E : ℕ} (hd : 0<d) (he : 0<E) (y : ℤ) :
    budgetTests P r d E k y ↔ ∃ w∈signedFibres r d y, cofinalRoots (P-C w) k := by
  constructor
  · intro tests
    by_contra! fail
    let S := signedFibres r d y
    have ob (j : S) : ∃ (m : ℕ), 0 < m ∧ ∃ B : ℕ, ∀ n : ℕ, B<n → Nat.IsAlmostPrime k n →
        ¬(m:ℤ) ∣ (P-C j.val).eval (n:ℤ) := by
      by_contra! all
      exact fail j.val j.prop all
    choose m pos B missing using ob
    let D := ∏ j : S,m j
    have dp : 0<D := prod_pos (fun j _ => pos j)
    obtain ⟨e,_,cp⟩ := exists_coprime_detector (d*D) y he
    have mp : 0<detector (d*D) y e := Nat.mul_pos
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
      (Nat.zero_lt_of_lt (layer_size (Nat.mul_pos hd dp) y _))
    obtain ⟨n,big,budget,hit⟩ := tests _ mp cp (∑ j : S, B j)
    obtain ⟨w,cl,val,small⟩ := recover_signed_parameter hd dp r e y (P.eval (n:ℤ)) hit
    let j : S := ⟨w,mem_filter.mpr ⟨mem_Icc.mpr (by omega),val⟩⟩
    have dv : m j ∣ D := dvd_prod_of_mem _ (mem_univ j)
    exact missing j n ((single_le_sum (f:=B) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_lt big) budget
      ((subtract_target P _ w _).mpr (cl.of_dvd (by exact_mod_cast dv)))
  · rintro ⟨w,mem,all⟩ M mp _ B
    let : NeZero M := ⟨mp.ne'⟩
    obtain ⟨T,tp,per⟩ := bilateral_period M ((r:ℤ)+d*w)
    obtain ⟨n,big,budget,hit⟩ := all T tp B
    refine ⟨n,big,budget,?_⟩
    rw [←(mem_filter.mp mem).2]
    exact per _ ((((subtract_target P _ w T).mp hit).mul_left (d:ℤ)).add_left r)

theorem finite_almost_prime_parameter_criterion {P : ℤ[X]} (R : ℤ → ℤ[X]) (r k : ℕ)
    {d E : ℕ} (hd : 0<d) (he : 0<E) (y : ℤ)
    (hR : ∀ w∈signedFibres r d y, UnitReduction (P-C w) (R w)) :
    budgetTests P r d E k y ↔ ∃ w∈signedFibres r d y, finiteBudget (R w) k := by
  rw [budget_tests_iff_fibre P r k hd he y]
  exact exists_congr fun w => and_congr_right fun mem => finite_budget_iff (hR w mem) k

#print axioms budget_tests_iff_fibre
#print axioms finite_almost_prime_parameter_criterion
end
end Arxiv.«2211.10788».FactorBudget
