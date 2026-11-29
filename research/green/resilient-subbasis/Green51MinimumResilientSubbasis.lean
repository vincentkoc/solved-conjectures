import Green51DeletionWitnessLowerBound
import Green51AffineMultiplicityGuarantee

/-! # Minimum size for a subbasis surviving every allowed deletion -/

open scoped Pointwise

open Finset Green50Downsets Green51AffineMultiplicity Module
open scoped Classical Pointwise
namespace Green51SparseReliability

def eligible {n : ℕ} (A : Finset (Cube n)) (b t k : ℕ) : Prop :=
  ∃ C⊆A,C.card=k ∧ ∃ S : AffineSubspace (ZMod 2) (Cube n),(S:Set (Cube n)).Nonempty ∧
    n≤finrank (ZMod 2) S.direction+b ∧ survives C (S:Set (Cube n)).toFinset t

noncomputable def cost {n : ℕ} (A : Finset (Cube n)) (b t : ℕ) : ℕ :=
  if ex : ∃ k,eligible A b t k then Nat.find ex else 2^n+1

theorem least_cost {n b t k : ℕ} {A : Finset (Cube n)} (yes : eligible A b t k) :
    eligible A b t (cost A b t) ∧ cost A b t ≤ k := by
  have ex := Exists.intro k yes
  rw [cost,dif_pos ex]
  exact ⟨Nat.find_spec ex,Nat.find_min' ex yes⟩

theorem lower_cost {n b t k : ℕ} {A : Finset (Cube n)} (hb : b<n) (yes : eligible A b t k) :
    (2*t+2)*2^(n-b) ≤ k^2 := by
  obtain ⟨C,_,rfl,S,live,dim,stable⟩ := yes
  obtain ⟨y,hy,yn⟩ := flat_nonzero hb S dim
  have need := many_needed C (S:Set (Cube n)).toFinset t stable ⟨y,Set.mem_toFinset.mpr hy,yn⟩
  obtain ⟨x,hx⟩ := live
  let pt : S := ⟨x,hx⟩
  letI : Nonempty S := ⟨pt⟩
  have count : (S:Set (Cube n)).toFinset.card=2^finrank (ZMod 2) S.direction := by
    rw [Set.toFinset_card]
    change Fintype.card S=_
    rw [←Fintype.card_congr (Equiv.vaddConst pt : S.direction ≃ S),
      Module.card_eq_pow_finrank (K:=ZMod 2),ZMod.card]
  rw [count] at need
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0<2)
    (show n-b≤finrank (ZMod 2) S.direction by omega))).trans need

end Green51SparseReliability

#print axioms Green51SparseReliability.eligible
#print axioms Green51SparseReliability.cost
#print axioms Green51SparseReliability.least_cost
#print axioms Green51SparseReliability.lower_cost
