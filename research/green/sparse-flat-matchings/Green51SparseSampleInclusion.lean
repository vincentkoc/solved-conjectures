import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Uniform graph samples and probabilities of forced labels -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V X Y : Type*} [Fintype V] [Fintype X] [Fintype Y] [DecidableEq V]

noncomputable def sample (e : V ≃ X × Y) (f : X → Y) : Finset V :=
  univ.image fun x => e.symm (x, f x)

theorem sample_card (e : V ≃ X × Y) (f : X → Y) : (sample e f).card = Fintype.card X := by
  classical
  rw [sample, card_image_of_injective]
  · exact card_univ
  · intro x x' h
    exact congrArg Prod.fst (e.symm.injective h)

noncomputable def containing (e : V ≃ X × Y) (U : Finset V) : Finset (X → Y) :=
  univ.filter fun f => U ⊆ sample e f

theorem forced_bound (e : V ≃ X × Y) (U : Finset V) :
    (containing e U).card * Fintype.card Y ^ U.card ≤ Fintype.card Y ^ Fintype.card X := by
  classical
  by_cases hex : (containing e U).Nonempty
  · obtain ⟨f₀, h₀⟩ := hex
    have sub₀ : U ⊆ sample e f₀ := (mem_filter.mp h₀).2
    have agree {f : X → Y} {v : V} (hv : v ∈ sample e f) : f (e v).1 = (e v).2 := by
      obtain ⟨x, _, rfl⟩ := mem_image.mp hv
      simp
    let T := U.image (fun v => (e v).1)
    have ct : T.card = U.card := by
      apply card_image_of_injOn
      intro a ha b hb h
      apply e.injective
      exact Prod.ext h ((agree (sub₀ ha)).symm.trans ((congrArg f₀ h).trans (agree (sub₀ hb))))
    have eqT {f : X → Y} (hf : f ∈ containing e U) {x : X} (hx : x ∈ T) : f x = f₀ x := by
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
      exact (agree ((mem_filter.mp hf).2 hv)).trans (agree (sub₀ hv)).symm
    let F := fun (f : ↥(containing e U)) (x : ↥(univ \ T)) => f.val x.val
    have inj : Function.Injective F := by
      intro a b h
      apply Subtype.ext
      funext x
      by_cases hx : x ∈ T
      · exact (eqT a.property hx).trans (eqT b.property hx).symm
      · exact congrFun h ⟨x, mem_sdiff.mpr ⟨mem_univ _, hx⟩⟩
    have le := Fintype.card_le_of_injective F inj
    simp only [Fintype.card_fun, Fintype.card_coe] at le
    have part : (univ \ T).card + U.card = Fintype.card X := by
      rw [← ct, card_sdiff_add_card_eq_card (subset_univ T), card_univ]
    calc
      _ ≤ Fintype.card Y ^ (univ \ T).card * Fintype.card Y ^ U.card :=
        Nat.mul_le_mul_right _ le
      _ = _ := by rw [← pow_add, part]
  · rw [not_nonempty_iff_eq_empty.mp hex]
    simp

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.sample
#print axioms Green51SparseFlatMatchings.sample_card
#print axioms Green51SparseFlatMatchings.containing
#print axioms Green51SparseFlatMatchings.forced_bound
