import Erdos722PrescribedPointIncidence
import Erdos722FreePointDenominator

/-! A Steiner design has a block outside any prescribed set of sufficiently few points. -/
namespace Erdos722.PrescribedPacking
open Finset
noncomputable section

def blockFactor (t k : ℕ) := packingFactor k*k.choose t

theorem design_mass {v t k : ℕ} {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign t k)
    (rank : t≤k) (large : 4*k≤v) : v^t≤blockFactor t k*D.card := by
  have total : k.choose t*D.card=v.choose t := by
    simpa using IntegralDesign.flag_count design ∅ (by simp)
  have cap := free_denominator (m:=0) (by omega) large rank
  simpa only [Nat.sub_zero,←total,blockFactor,Nat.mul_assoc] using cap

theorem block_avoiding_points {v t k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign t k) (W : Finset (Fin v)) (tp : 0<t) (rank : t≤k)
    (large : 4*k≤v) (small : blockFactor t k*W.card<v) : ∃ B∈D,Disjoint B W := by
  by_contra! trapped
  let through (x : Fin v) := D.filter ({x}⊆·)
  have cover : D⊆W.biUnion through := by
    intro B mem
    obtain ⟨x,inB,inW⟩ := Finset.not_disjoint_iff.mp (trapped B mem)
    exact mem_biUnion.mpr ⟨x,inW,mem_filter.mpr ⟨mem,singleton_subset_iff.mpr inB⟩⟩
  have card : D.card≤W.card*v^(t-1) := by
    refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
    calc
      _ ≤ ∑ _x∈W,v^(t-1) := by
        apply sum_le_sum
        intro x _
        simpa [through] using through_small design rank {x} (by simp; omega)
      _ = _ := by simp
  have one : t-1+1=t := by omega
  have product : v*D.card≤W.card*v^t := (Nat.mul_le_mul_left _ card).trans_eq (by
    rw [←one] at ⊢; simp only [Nat.add_sub_cancel,pow_succ]; ac_rfl)
  have upper : (v^t)*v≤(v^t)*(blockFactor t k*W.card) := calc
    _ ≤ (blockFactor t k*D.card)*v := Nat.mul_le_mul_right _ (design_mass design rank large)
    _ = blockFactor t k*(v*D.card) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left _ product).trans_eq (by ac_rfl)
  exact small.not_ge (Nat.le_of_mul_le_mul_left upper (Nat.pow_pos (by omega)))

#print axioms blockFactor
#print axioms design_mass
#print axioms block_avoiding_points
end
end Erdos722.PrescribedPacking
