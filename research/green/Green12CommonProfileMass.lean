import Mathlib

/-! # Reciprocal mass of realized profiles in a finite sample space -/

namespace Green12CommonProfileMass

open Finset

theorem reciprocal_sum {α β : Type*} [Fintype α] [DecidableEq β] (f : α → β) :
    (∑ x : α, (((univ.filter fun y => f y=f x).card:ℝ)⁻¹)) = ((univ.image f).card:ℝ) := by
  classical
  let S := univ.image f
  have expr (v : β) (hv : v ∈ S) :
      (∑ x ∈ univ.filter (fun y : α => f y=v), (((univ.filter fun y => f y=f x).card:ℝ)⁻¹)) = 1 := by
    obtain ⟨u,_,hu⟩ := mem_image.mp hv
    have pos : 0 < (univ.filter fun y => f y=v).card := card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_univ _,hu⟩⟩
    calc
      _ = ∑ _x ∈ univ.filter (fun y : α => f y=v), (((univ.filter fun y => f y=v).card:ℝ)⁻¹) := by
        apply sum_congr rfl
        intro x hx
        rw [(mem_filter.mp hx).2]
      _ = _ := by simp [ne_of_gt pos]
  calc
    _ = ∑ v ∈ S, ∑ x ∈ univ.filter (fun y : α => f y=v), (((univ.filter fun y => f y=f x).card:ℝ)⁻¹) :=
      (sum_fiberwise_of_maps_to (fun x _ => mem_image_of_mem f (mem_univ x)) _).symm
    _ = ∑ _v ∈ S, (1:ℝ) := sum_congr rfl expr
    _ = _ := by simp [S]

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)

def profile (t : Fin 3 → A) : G × G :=
  ((t 1:G)-(t 0:G),(t 2:G)-(t 0:G))

def realized : Finset (G × G) := univ.image (profile A)

def shifts (t : Fin 3 → A) : Finset G := univ.filter fun z => ∀ i, (t i:G)+z ∈ A

theorem shifts_pos (t : Fin 3 → A) : 0 < (shifts A t).card :=
  card_pos.mpr ⟨0,mem_filter.mpr ⟨mem_univ _,by simp⟩⟩

omit [Fintype G] [DecidableEq G] in
theorem translate_of_profile {u t : Fin 3 → A} (eq : profile A u=profile A t) (i : Fin 3) :
    (t i:G)+((u 0:G)-(t 0:G)) = (u i:G) := by
  have b := congrArg Prod.fst eq
  have c := congrArg Prod.snd eq
  have diff : (u i:G)-(u 0:G) = (t i:G)-(t 0:G) := by
    fin_cases i
    · simp
    · exact b
    · exact c
  calc
    _ = ((t i:G)-(t 0:G))+(u 0:G) := by abel
    _ = _ := by rw [← diff,sub_add_cancel]

/-- A translate of a fixed triple is uniquely determined by the shift of its
first entry. This identifies common neighbors with a profile fibre. -/
theorem shifts_card (t : Fin 3 → A) :
    (shifts A t).card = (univ.filter fun u => profile A u=profile A t).card := by
  classical
  symm
  apply card_nbij' (fun u : Fin 3 → A => (u 0:G)-(t 0:G)) (fun z : G => fun i =>
    if h : (t i:G)+z ∈ A then ⟨(t i:G)+z,h⟩ else t i)
  · intro u hu
    have eq := (mem_filter.mp hu).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro i
    have translate := translate_of_profile A eq i
    rw [translate]
    exact (u i).property
  · intro z hz
    have ok := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    dsimp [profile]
    simp [ok]
  · intro u hu
    have eq := (mem_filter.mp hu).2
    funext i
    have translate := translate_of_profile A eq i
    apply Subtype.ext
    simp [translate,(u i).property]
  · intro z hz
    have ok := (mem_filter.mp hz).2
    simp [ok]

theorem reciprocal_shifts :
    (∑ t : Fin 3 → A, (((shifts A t).card:ℝ)⁻¹)) = ((realized A).card:ℝ) := by
  simp only [shifts_card]
  exact reciprocal_sum (profile A)

end Green12CommonProfileMass

#print axioms Green12CommonProfileMass.reciprocal_sum
#print axioms Green12CommonProfileMass.profile
#print axioms Green12CommonProfileMass.realized
#print axioms Green12CommonProfileMass.shifts
#print axioms Green12CommonProfileMass.shifts_pos
#print axioms Green12CommonProfileMass.translate_of_profile
#print axioms Green12CommonProfileMass.shifts_card
#print axioms Green12CommonProfileMass.reciprocal_shifts
