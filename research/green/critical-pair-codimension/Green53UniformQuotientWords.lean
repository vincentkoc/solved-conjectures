import Green53ConditionalFrameWords
import Green53QuotientFrameTransport

/-! # The column words of a uniformly sampled invertible frame -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

noncomputable def live_words (n : ℕ) (W : Type*) [Fintype W] [AddCommGroup W] [Module F W] :=
  univ.filter fun w : Fin n→W => Function.Surjective (combine w)

theorem frame_word_move {n : ℕ} (Q : Cube n→ₗ[F] W) (u v : Fin n→W)
    (hu : Function.Surjective (combine u)) (hv : Function.Surjective (combine v)) :
    ∃ e : Frame n≃Frame n,∀ b,(read_quotient Q b=u ↔ read_quotient Q (e b)=v) := by
  obtain ⟨s,hs⟩ := quotient_transport _ _ hu hv
  let e : Frame n≃Frame n := {
    toFun := fun b => b.trans s.symm
    invFun := fun b => b.trans s
    left_inv := fun b => by ext x; simp
    right_inv := fun b => by ext x; simp }
  have eqn (b : Frame n) : combine (read_quotient Q (e b))=(combine (read_quotient Q b)).comp s.toLinearMap := by
    rw [combine_read,combine_read]
    rfl
  have inj : Function.Injective (@combine W _ _ n) := by
    intro f g id
    funext j
    simpa only [combine_column] using LinearMap.congr_fun id (unit_word j)
  refine ⟨e,fun b => ⟨fun h => inj (by rw [eqn,h,hs]),fun h => inj ?_⟩⟩
  have id := eqn b
  rw [h,←hs] at id
  apply LinearMap.ext
  intro x
  obtain ⟨z,rfl⟩ := s.surjective x
  exact (LinearMap.congr_fun id z).symm

theorem full_rank_lower {n : ℕ} (Q : Cube n→ₗ[F] W) (onto : Function.Surjective Q)
    (P : (Fin n→W)→Prop) (live : ∀ w,P w → Function.Surjective (combine w)) :
    mass P ≤ mass (fun b : Frame n => P (read_quotient Q b)) := by
  apply orbit_law (read_quotient Q) (live_words n W)
  · intro b
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [combine_read]
    exact onto.comp b.symm.surjective
  · intro u hu v hv
    exact frame_word_move Q u v (mem_filter.mp hu).2 (mem_filter.mp hv).2
  · exact fun w hw => mem_filter.mpr ⟨mem_univ _,live w hw⟩

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.live_words
#print axioms Green53CriticalPairCodimension.frame_word_move
#print axioms Green53CriticalPairCodimension.full_rank_lower
