import Green53AlignedBasisDifferences

/-! # Every prescribed pattern outside balls in aligned bases -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset
open scoped Classical Pointwise
variable {J I P : Type*} [Fintype J] [Fintype I] [Fintype P]

noncomputable def outside (b : I → (J → F) ≃ₗ[F] (J → F)) (c : I → J → F)
    (R : ℕ) : Finset (J → F) :=
  univ.filter fun x => ∀ i, R < hammingDist (b i x) (c i)

/-- Uniform lower bound for the number of surviving translates of any pattern,
with the erased translates charged to their individual pattern points. -/
theorem robust_pattern (W : Submodule F (J → F)) (b : I → (J → F) ≃ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+Fintype.card I*Fintype.card P+Module.finrank F ((J → F) ⧸ W) < Fintype.card J) :
    2^Fintype.card J ≤ (Fintype.card J+1)^(2^(Fintype.card I*Fintype.card P))*
      ((univ.filter (fun x : J → F => ∀ v, x+p v ∈ outside b c R \ T)).card + Fintype.card P*T.card) := by
  classical
  let m := Fintype.card I*Fintype.card P+Module.finrank F ((J → F) ⧸ W)
  let G := pattern_slab (fun i => (b i).toLinearMap) c p m
  have bound := aligned_pattern_count W (fun i => (b i).toLinearMap) π agree c p
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply (damaged_starts G p T).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨good,avoid⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _,fun v => mem_sdiff.mpr ⟨?_,avoid v⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have near := ((mem_filter.mp good).2 i v).1
  change Fintype.card J ≤ 2*hammingDist (b i (x+p v)) (c i)+m at near
  rw [Nat.add_assoc] at room
  change 2*R+m<Fintype.card J at room
  omega

/-- In particular, below the stated radius the complement still doubles to the
entire space after an arbitrary small erasure, with no exceptional basis tuples. -/
theorem full_differences (W : Submodule F (J → F)) (b : I → (J → F) ≃ₗ[F] (J → F))
    (π : I → Equiv.Perm J) (agree : ∀ i h, h∈W → ∀ j, b i h j=h (π i j))
    (c : I → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+Fintype.card I*2+Module.finrank F ((J → F) ⧸ W) < Fintype.card J)
    (small : (Fintype.card J+1)^(2^(Fintype.card I*2))*(2*T.card) < 2^Fintype.card J) :
    (outside b c R \ T)+(outside b c R \ T) = univ := by
  classical
  apply eq_univ_of_forall
  intro y
  let p (v : Bool) : J → F := if v then y else 0
  have h := robust_pattern W b π agree c p T R (by simpa using room)
  simp only [Fintype.card_bool] at h
  have non : (univ.filter (fun x : J → F => ∀ v, x+p v ∈ outside b c R \ T)).Nonempty := by
    by_contra empty
    have no (x : J → F) : ¬∀ v, x+p v∈outside b c R \ T := fun ok => empty ⟨x,mem_filter.mpr ⟨mem_univ x,ok⟩⟩
    simp only [no,filter_false,card_empty,zero_add] at h
    exact (not_lt_of_ge h) small
  obtain ⟨x,hx⟩ := non
  have values := (mem_filter.mp hx).2
  have a : x∈outside b c R \ T := by simpa [p] using values false
  have b' : x+y∈outside b c R \ T := by simpa [p] using values true
  exact mem_add.mpr ⟨x,a,x+y,b',by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.outside
#print axioms Green53AlignedBallPatterns.robust_pattern
#print axioms Green53AlignedBallPatterns.full_differences
