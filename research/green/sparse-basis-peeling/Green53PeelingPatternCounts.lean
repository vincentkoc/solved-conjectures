import Green53ThinBasisPeeling
import Green53BoundedFramePatterns

/-! # Pattern counts for arbitrary bases with sparse rows -/

open scoped Pointwise

namespace Green53ThinBasisPeeling
open Finset Green53SparseFrameReadings
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable {I J P : Type*} [Fintype I] [Fintype J] [Fintype P]

/-- There is no bound on the number of rows using an input coordinate. -/
theorem row_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (B : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+depth B (Fintype.card I) (Fintype.card J)*
      signed_bound (Fintype.card (I×P)) (2*(B*Fintype.card I)) < Fintype.card J) :
    2^Fintype.card J ≤ signDen (Fintype.card (I×P)) (2*(B*Fintype.card I)) (Fintype.card J)^
      depth B (Fintype.card I) (Fintype.card J)*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) := by
  obtain ⟨col,v,small,orientation,load⟩ := thin_orientation b B width
  exact oriented_patterns b col v orientation _ _ small load c p T R room

/-- In a covering by sparse basis balls, the remainder has full sumset despite
arbitrary bounded erasures, once the displayed finite inequalities hold. -/
theorem row_differences (b : I → (J → F) ≃ₗ[F] (J → F)) (B : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (c : I → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+depth B (Fintype.card I) (Fintype.card J)*
      signed_bound (Fintype.card I*2) (2*(B*Fintype.card I)) < Fintype.card J)
    (small : signDen (Fintype.card I*2) (2*(B*Fintype.card I)) (Fintype.card J)^
      depth B (Fintype.card I) (Fintype.card J)*(2*T.card) < 2^Fintype.card J) :
    (outside b c R \ T)+(outside b c R \ T)=univ := by
  classical
  apply eq_univ_of_forall
  intro y
  let p (u : Bool) : J → F := if u then y else 0
  have h := row_patterns b B width c p T R (by simpa using room)
  simp only [Fintype.card_prod,Fintype.card_bool] at h
  have non : (univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).Nonempty := by
    by_contra empty
    have no (x : J → F) : ¬∀ u, x+p u∈outside b c R \ T := fun ok => empty ⟨x,mem_filter.mpr ⟨mem_univ x,ok⟩⟩
    simp only [no,filter_false,card_empty,zero_add] at h
    exact (not_lt_of_ge h) small
  obtain ⟨x,hx⟩ := non
  have values := (mem_filter.mp hx).2
  have a : x∈outside b c R \ T := by simpa [p] using values false
  have b' : x+y∈outside b c R \ T := by simpa [p] using values true
  exact mem_add.mpr ⟨x,a,x+y,b',by rw [←add_assoc,ZModModule.add_self,zero_add]⟩
end Green53ThinBasisPeeling

#print axioms Green53ThinBasisPeeling.row_patterns
#print axioms Green53ThinBasisPeeling.row_differences
