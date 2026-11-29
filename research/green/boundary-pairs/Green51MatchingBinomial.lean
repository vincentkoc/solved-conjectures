import Green51MissingDirectionGraphs
import Mathlib.Data.Finset.Powerset

/-! # The size distribution of partial binary graphs -/

open scoped Pointwise

namespace Green51MatchingProfiles
open Finset
open scoped Classical Pointwise
variable {W : Type*} [Fintype W] [DecidableEq W]

noncomputable def profile (W : Type*) [Fintype W] [DecidableEq W] (k : ℕ) :
    Finset (Finset (W × F)) := univ.filter fun B => graphLike B ∧ B.card=k

omit [Fintype W] in
theorem proj_size (B : Finset (W × F)) (h : graphLike B) : (proj B).card=B.card := by
  apply card_image_of_injOn
  rintro ⟨x,a⟩ ha ⟨y,b⟩ hb eq
  change x=y at eq
  subst y
  exact Prod.ext rfl (h x a b ha hb)

theorem binomial_profile (k : ℕ) :
    (profile W k).card=(Fintype.card W).choose k * 2^k := by
  classical
  let J := (univ : Finset W).powersetCard k
  have lands : ((profile W k : Finset _) : Set (Finset (W × F))).MapsTo proj J := by
    intro B hB
    obtain ⟨like,ct⟩ := (mem_filter.mp hB).2
    exact mem_powersetCard.mpr ⟨subset_univ _,(proj_size B like).trans ct⟩
  have fiber (D : Finset W) (hD : D∈J) : ((profile W k).filter fun B => proj B=D).card=2^k := by
    have size := (mem_powersetCard.mp hD).2
    let E := (profile W k).filter fun B => proj B=D
    have test (B : Finset (W × F)) : B∈E ↔ proj B=D ∧ graphLike B := by
      simp only [E,profile,mem_filter,mem_univ,true_and]
      constructor
      · exact fun h => ⟨h.2,h.1.1⟩
      · rintro ⟨p,like⟩
        exact ⟨⟨like,by rw [←proj_size B like,p,size]⟩,p⟩
    let e : E ≃ {B : Finset (W × F) // proj B=D ∧ graphLike B} :=
      Equiv.subtypeEquivRight test
    have cc := Fintype.card_congr (e.trans (graphEquiv D).symm)
    simpa only [Fintype.card_coe,Fintype.card_fun,show Fintype.card F=2 by decide,size,E] using cc
  rw [card_eq_sum_card_fiberwise lands]
  calc
    _ = ∑ _D∈J,2^k := sum_congr rfl fiber
    _ = _ := by simp [J]

end Green51MatchingProfiles

#print axioms Green51MatchingProfiles.profile
#print axioms Green51MatchingProfiles.proj_size
#print axioms Green51MatchingProfiles.binomial_profile
