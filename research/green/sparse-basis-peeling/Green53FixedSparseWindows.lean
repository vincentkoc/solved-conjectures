import Green53FiniteStateBalance
import Green53PeelingLogBounds

/-! # Constant radius loss for arbitrary bases with bounded row widths -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset Green53SparseFrameReadings Green53ThinBasisPeeling
open Green53AlignedBallPatterns (outside damaged_starts)
open scoped Classical Pointwise
variable {I P J : Type*} [Fintype I] [Fintype P] [Fintype J]

theorem fixed_patterns (b : I → (J → F) ≃ₗ[F] (J → F)) (B : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (c : I → J → F) (p : P → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+stateRadius (Fintype.card (I×P)) (2*(B*Fintype.card I)) < Fintype.card J) :
    2^Fintype.card J ≤ (2*signDen (Fintype.card (I×P)) (2*(B*Fintype.card I)) (Fintype.card J))^
      depth B (Fintype.card I) (Fintype.card J)*
      ((univ.filter (fun x : J → F => ∀ u, x+p u∈outside b c R \ T)).card+Fintype.card P*T.card) := by
  classical
  let m := Fintype.card (I×P)
  let D := 2*(B*Fintype.card I)
  let L := depth B (Fintype.card I) (Fintype.card J)
  obtain ⟨col,v,small,ord,load⟩ := thin_orientation b B width
  let G := univ.filter fun x:J → F => ∀ r, |(reading (frameSupport b) (frameWeight b c p) x r:ℝ)| ≤ (stateRadius m D:ℝ)
  have bound := finite_readings (frameSupport b) v col ord (frameWeight b c p) D L small
    (frame_load b c p v D load)
  apply bound.trans
  apply Nat.mul_le_mul_left
  apply (damaged_starts G p T).trans
  apply Nat.add_le_add_right
  apply card_le_card
  intro x hx
  obtain ⟨good,avoid⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_univ _,fun u => mem_sdiff.mpr ⟨?_,avoid u⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩
  have g := (mem_filter.mp good).2 (Fintype.equivFin (I×P) (i,u))
  rw [frame_score] at g
  have le := (abs_le.mp g).2
  have free : 2*(R:ℝ)+(stateRadius m D:ℝ)<(Fintype.card J:ℝ) := by exact_mod_cast room
  have far : (R:ℝ)<(hammingDist (b i (x+p u)) (c i):ℝ) := by linarith only [free,le]
  exact_mod_cast far

theorem fixed_differences (b : I → (J → F) ≃ₗ[F] (J → F)) (B : ℕ)
    (width : ∀ e, (frameSupport b e).card ≤ B)
    (c : I → J → F) (T : Finset (J → F)) (R : ℕ)
    (room : 2*R+stateRadius (Fintype.card I*2) (2*(B*Fintype.card I)) < Fintype.card J)
    (small : (2*signDen (Fintype.card I*2) (2*(B*Fintype.card I)) (Fintype.card J))^
      depth B (Fintype.card I) (Fintype.card J)*(2*T.card) < 2^Fintype.card J) :
    (outside b c R \ T)+(outside b c R \ T)=univ := by
  classical
  apply eq_univ_of_forall
  intro y
  let p (u : Bool) : J → F := if u then y else 0
  have h := fixed_patterns b B width c p T R (by simpa using room)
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
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.fixed_patterns
#print axioms Green53FiniteSigningTypes.fixed_differences
