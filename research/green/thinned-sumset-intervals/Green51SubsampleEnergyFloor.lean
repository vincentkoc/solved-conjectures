import Green51SubsamplePairEnergy
import Green51WeightedEditOverlap
import Green51SliceRepresentationMass

/-! # Every subsample pays for a small sumset in the energy of its parent -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51HereditaryEditRadius
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

def ordered_energy {n : ℕ} (P : Finset (Cube n)) := ∑ d : Cube n,(weight P d)^2

theorem subsample_energy {n : ℕ} {P B : Finset (Cube n)} (bp : B⊆P) :
    B.card^4≤(B+B).card*ordered_energy P := by
  classical
  have support {z : Cube n} (h : z∉B+B) : weight B z=0 := by
    unfold weight representatives
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨m,k⟩ := mem_filter.mp hx
    apply h
    have eq : (z+x)+x=z := by rw [add_assoc,ZModModule.add_self,add_zero]
    exact mem_add.mpr ⟨_,k,_,m,eq⟩
  have total : (∑ z∈B+B,weight B z)=B.card^2 := by
    rw [←Green51UniformSliceConcentration.total_representations B]
    exact sum_subset_zero_on_sdiff (subset_univ _) (fun i hi => support (mem_sdiff.mp hi).2) (fun _ _ => rfl)
  have q := sum_mul_sq_le_sq_mul_sq (R:=ℕ) (B+B) (fun _ => 1) (weight B)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.cast_id,total,←pow_mul,Nat.reduceMul] at q
  have upper : (∑ z∈B+B,(weight B z)^2)≤ordered_energy P :=
    (sum_le_sum (fun z _ => Nat.pow_le_pow_left (weight_mono bp z) 2)).trans (sum_le_univ_sum_of_nonneg (by intros;omega))
  exact q.trans (Nat.mul_le_mul_left _ upper)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.ordered_energy
#print axioms Green51ThinnedSumsetInterval.subsample_energy
