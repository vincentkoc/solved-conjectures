import Green51EvenCubicCriticalCutoffs
import Green51OddCubicCriticalCutoff

/-! # different coverage probabilities in even and odd field dimensions -/

open scoped Pointwise

open Green51FibreBalance Green51EvenRelationCovers
open scoped Classical

namespace Green51CriticalCubicParity

theorem critical_window {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m)
    (z : Fin (2*m-1) → K) (z' : Fin (2*m) → K) :
    (Odd m → coverProbability z 2 ≤ 2/(Fintype.card K:ℝ)) ∧
    (Even m → ∀ e : ℕ, 7/32-4/(Fintype.card K:ℝ) ≤ coverProbability z e ∧
      3/8-4/(Fintype.card K:ℝ) ≤ coverProbability z' e) :=
  ⟨fun odd => odd_cutoff hm dim odd z, fun ev e => even_cutoffs hm dim ev z z' e⟩

theorem separated (δ : ℝ) (small : 0 < δ) :
    ∃ Q : ℕ, ∀ (K : Type*) [Field K] [CharP K 2] [Algebra F K] [Fintype K]
      (m : ℕ), 2 ≤ m → Module.finrank F K=m → Q ≤ Fintype.card K →
      ∀ z : Fin (2*m-1) → K,
        (Odd m → coverProbability z 2 < δ) ∧
        (Even m → ∀ e : ℕ, 7/32-δ < coverProbability z e) := by
  obtain ⟨Q,hQ⟩ := exists_nat_gt (4/δ)
  refine ⟨Q,?_⟩
  intro K field ch alg ft m hm dim large z
  have qpos : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  have h : 4/δ < (Fintype.card K:ℝ) := hQ.trans_le (by exact_mod_cast large)
  have tiny : (4:ℝ)/Fintype.card K < δ := by
    apply (div_lt_iff₀ qpos).mpr
    simpa [mul_comm] using (div_lt_iff₀ small).mp h
  constructor
  · intro odd
    have b := odd_cutoff hm dim odd z
    exact b.trans_lt ((div_le_div_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) qpos.le).trans_lt tiny)
  · intro ev e
    have b := (even_cutoffs hm dim ev z (fun _ => 0) e).1
    linarith only [b,tiny]

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.critical_window
#print axioms Green51CriticalCubicParity.separated
