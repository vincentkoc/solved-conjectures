import Green51RadialDistanceCapacity

/-! # Odd forbidden directions have the exact half-cube capacity -/

open scoped Pointwise

namespace Green51SymmetricLayers

open Finset Green50Downsets Green50Sharp
open scoped Pointwise Classical

theorem missing_half {n : ℕ} {A : Finset (Cube (n+1))} {z : Cube (n+1)}
    (miss : z ∉ A + A) : A.card ≤ 2^n := by
  let B := A.map (Equiv.addRight z).toEmbedding
  have dis : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hB
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hB
    apply miss
    refine mem_add.mpr ⟨y,hy,y+z,hx,?_⟩
    rw [← add_assoc,ZModModule.add_self,zero_add]
  have h := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis,show B.card = A.card by simp [B]] at h
  simpa [Cube,Fintype.card_fun,pow_succ] using (show A.card ≤ 2^n by
    simp [Cube,Fintype.card_fun,pow_succ] at h; omega)

theorem alternating_odd_direction {n d : ℕ} (odd : d%2=1) :
    Avoids n d (alternating n) := by
  intro i hi j hj eq
  have ip := (mem_filter.mp hi).2
  have jp := (mem_filter.mp hj).2
  obtain ⟨a,b,c,l,r,w,_⟩ := eq
  omega

theorem odd_weight_capacity {n : ℕ} (z : Cube (n+1)) (odd : (supp z).card % 2 = 1) :
    IsGreatest (missingSizes z) (2^n) := by
  constructor
  · let S := alternating (n+1)
    refine ⟨radial (n+1) S,(invariant_iff _).mpr (radial_symm _ _),
      (missing_iff S z).mpr (alternating_odd_direction odd),?_⟩
    rw [radial_card,alternating_sum]
    exact Nat.sum_range_choose n
  · rintro _ ⟨A,_,miss,rfl⟩
    exact missing_half miss

end Green51SymmetricLayers

#print axioms Green51SymmetricLayers.missing_half
#print axioms Green51SymmetricLayers.alternating_odd_direction
#print axioms Green51SymmetricLayers.odd_weight_capacity
