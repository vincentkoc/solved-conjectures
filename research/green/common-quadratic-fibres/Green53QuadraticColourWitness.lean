import Green53CommonAffineFibreFlat
import Green53QuadraticCoordinatePolar

/-! # One popular affine witness for every nonempty union of the assigned fibres -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical Pointwise
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]

theorem quadratic_partition {d K : ℕ} (f : U → Fin d → F)
    (deg : ∀ i, Degree 2 (fun x => f x i)) (label : (Fin d → F) → Fin K)
    (A : Fin K → Set U) (assign : ∀ x i, x ∈ A i ↔ label (f x)=i) :
    ∃ S : AffineSubspace F U, (S : Set U).Nonempty ∧
      Module.finrank F U ≤ Module.finrank F S.direction + 4*d^2 ∧
      ∀ i, (A i).Nonempty → (S : Set U) ⊆ A i + A i ∧
        ∀ z ∈ S, Fintype.card U ≤
          (univ.filter (fun x => x ∈ A i ∧ x+z ∈ A i)).card * 2^(3*d) := by
  classical
  obtain ⟨a,W,dim,all⟩ := common_affine_differences f (coordinate_polar f deg) (coordinate_polar_law f deg)
  let S := AffineSubspace.mk' a W
  refine ⟨S,⟨a,AffineSubspace.self_mem_mk' a W⟩,?_,?_⟩
  · dsimp only [S]
    rw [AffineSubspace.direction_mk']
    exact dim
  · rintro i ⟨b,hb⟩
    have inside (x : U) (h : f x=f b) : x ∈ A i :=
      (assign x i).mpr (h ▸ (assign b i).mp hb)
    have popular (z : U) (hz : z ∈ S) : Fintype.card U ≤
        (univ.filter (fun x => x ∈ A i ∧ x+z ∈ A i)).card * 2^(3*d) := by
      have hw : z-a ∈ W := AffineSubspace.mem_mk'.mp hz
      have count := all (f b) ⟨b,rfl⟩ (z-a) hw
      rw [add_sub_cancel] at count
      apply count.trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      intro x hx
      obtain ⟨e₁,e₂⟩ := (mem_filter.mp hx).2
      exact mem_filter.mpr ⟨mem_univ _,inside x e₁,inside (x+z) e₂⟩
    refine ⟨?_,popular⟩
    intro z hz
    let P := univ.filter (fun x => x ∈ A i ∧ x+z ∈ A i)
    have count : Fintype.card U ≤ P.card * 2^(3*d) := popular z hz
    have ne : P.card ≠ 0 := fun h => by
      rw [h,zero_mul] at count
      exact (not_le_of_gt Fintype.card_pos) count
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero ne)
    have hh := (mem_filter.mp hx).2
    exact ⟨x,hh.1,x+z,hh.2,by change x+(x+z)=z; rw [← add_assoc,ZModModule.add_self,zero_add]⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.quadratic_partition
