import MargulisCompactLifts

/-! A uniform short-vector exclusion on compact subsets of the space of unimodular lattices. -/

open Matrix Finset Set
open scoped BigOperators MatrixGroups

namespace Margulis.ProductMinimum

def castVec {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => (z i : ℝ)

theorem inverse_budget_bound {n : ℕ} (g : SL(n,ℝ)) (v : Fin n → ℝ) (i : Fin n) :
    |((g⁻¹ : SL(n,ℝ)).val *ᵥ v) i| ≤ inverseBudget g * ‖v‖ := by
  let A := (g⁻¹ : SL(n,ℝ)).val
  have row : ∑ j, |A i j| ≤ inverseBudget g :=
    Finset.single_le_sum (f := fun k => ∑ j, |A k j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
  calc
    _ ≤ ∑ j, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |A i j| * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j, |A i j|) * ‖v‖ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right row (norm_nonneg _)

theorem integer_separation {n : ℕ} (g : SL(n,ℝ)) (z : Fin n → ℤ) (hz : z ≠ 0) :
    1 ≤ inverseBudget g * ‖g.val *ᵥ castVec z‖ := by
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by contrapose! hz; funext i; exact hz i
  have one : (1:ℤ) ≤ |z i| := by have := abs_pos.mpr hi; omega
  have realOne : (1:ℝ) ≤ |castVec z i| := by unfold castVec; exact_mod_cast one
  have back : (g⁻¹ : SL(n,ℝ)).val *ᵥ (g.val *ᵥ castVec z) = castVec z := by
    have prod : (g⁻¹ : SL(n,ℝ)).val * g.val = 1 :=
      congrArg (fun A : SL(n,ℝ) => A.val) (inv_mul_cancel g)
    rw [mulVec_mulVec,prod,one_mulVec]
  have bd := inverse_budget_bound g (g.val *ᵥ castVec z) i
  rw [back] at bd
  exact realOne.trans bd

theorem same_lattice_vector {n : ℕ} {g h : SL(n,ℝ)}
    (eq : (QuotientGroup.mk g : SL(n,ℝ) ⧸ intLattice n) = QuotientGroup.mk h)
    (z : Fin n → ℤ) (hz : z ≠ 0) :
    ∃ t : Fin n → ℤ, t ≠ 0 ∧ h.val *ᵥ castVec z = g.val *ᵥ castVec t := by
  obtain ⟨A,_,hA⟩ := QuotientGroup.eq.mp eq
  let t := A.val *ᵥ z
  have inj := A.val.mulVec_injective_of_det_ne_zero (by simp [A.property])
  have nt : t ≠ 0 := fun ht => hz (inj (by simpa [t] using ht))
  have hrep : h = g * SpecialLinearGroup.map (Int.castRingHom ℝ) A := by
    rw [hA,mul_inv_cancel_left]
  refine ⟨t,nt,?_⟩
  rw [hrep]
  change (g.val * (SpecialLinearGroup.map (Int.castRingHom ℝ) A).val) *ᵥ _ = _
  rw [← mulVec_mulVec]
  congr 1
  funext i
  change ((Int.castRingHom ℝ).mapMatrix A.val *ᵥ castVec z) i = _
  simp [castVec,t,mulVec,dotProduct]

theorem compact_separation {n : ℕ} (K : Set (SL(n,ℝ) ⧸ intLattice n)) (compact : IsCompact K) :
    ∃ c : ℝ, 0 < c ∧ ∀ (h : SL(n,ℝ)), QuotientGroup.mk h ∈ K →
      ∀ z : Fin n → ℤ, z ≠ 0 → c ≤ ‖h.val *ᵥ castVec z‖ := by
  obtain ⟨N,lift⟩ := compact_lifts K compact
  refine ⟨1 / ((N:ℝ)+1),by positivity,?_⟩
  intro h hK z hz
  obtain ⟨g,he,hg⟩ := lift _ hK
  obtain ⟨t,ht,eq⟩ := same_lattice_vector he z hz
  rw [eq,div_le_iff₀ (by positivity)]
  have le := integer_separation g t ht
  have := mul_le_mul_of_nonneg_right (show inverseBudget g ≤ (N:ℝ)+1 by linarith) (norm_nonneg (g.val *ᵥ castVec t))
  linarith only [le,this]

#print axioms Margulis.ProductMinimum.compact_separation

end Margulis.ProductMinimum
