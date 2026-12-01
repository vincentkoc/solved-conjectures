import BinaryMatchingSquareMultiplicity
import Mathlib.Algebra.MvPolynomial.Expand
import Mathlib.Algebra.MvPolynomial.Coeff

/-! The generating polynomial for a minimally changed coset. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

variable {V : Type*} [AddCommGroup V] [Fintype V]

abbrev Minimum (g : Pairing V) := {f : Pairing V // (directionProfile f g).degree=4}

theorem single_direction (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0)
    (f : Minimum (translate two ha)) :
    ∃ b : V, directionProfile f.val (translate two ha) = Finsupp.single b 4 := by
  obtain ⟨b,x,hb,hba,eq⟩ := square_representation two ha f.property
  exact ⟨b,eq ▸ switch_profile two ha hb hba x⟩

noncomputable def direction (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0)
    (f : Minimum (translate two ha)) : V := (single_direction two ha f).choose

theorem weight_direction (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0)
    (f : Minimum (translate two ha)) :
    directionProfile f.val (translate two ha) = Finsupp.single (direction two ha f) 4 :=
  (single_direction two ha f).choose_spec

open Classical in
theorem direction_fiber (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (b : V) :
    (univ.filter (fun f : Minimum (translate two ha) => direction two ha f=b)).card =
      if b=0 ∨ b=a then 0 else Fintype.card V / 4 := by
  rw [← local_two_edge_count two ha b]
  let g := translate two ha
  have deg (x : Pairing V) (h : directionProfile x g = Finsupp.single b 4) :
      (directionProfile x g).degree=4 := by rw [h,Finsupp.degree_single]
  refine card_bij' (fun f _ => f.val) (fun x hx => (⟨x,deg x (mem_filter.mp hx).2⟩ : Minimum g)) ?_ ?_ ?_ ?_
  · intro f hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rw [weight_direction two ha f,(mem_filter.mp hf).2]
  · intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have eq := weight_direction two ha (⟨x,deg x (mem_filter.mp hx).2⟩ : Minimum g)
    have target := eq.symm.trans (show directionProfile x g = Finsupp.single b 4 from (mem_filter.mp hx).2)
    simpa [Finsupp.single_eq_single_iff] using target
  · intro _ _
    rfl
  · intro _ _
    rfl

open Classical in
noncomputable def colorWeight (a b : V) : ℕ :=
  if b=0 ∨ b=a then 0 else Fintype.card V / 4

open Classical in
theorem minimum_polynomial (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) :
    localPolynomial (fun f : Minimum (translate two ha) => directionProfile f.val (translate two ha)) =
      expand 4 (∑ b : V, colorWeight a b • (X b : MvPolynomial V ℕ)) := by
  let c := direction two ha
  let F (b : V) : MvPolynomial V ℕ := monomial (Finsupp.single b 4) 1
  calc
    _ = ∑ x : Minimum (translate two ha), F (c x) := by
      unfold localPolynomial
      apply sum_congr rfl
      intro x _
      exact congrArg (fun v => monomial v (1:ℕ)) (weight_direction two ha x)
    _ = ∑ b : V, ∑ x ∈ univ.filter (fun x => c x=b), F (c x) := by
      symm
      exact sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=c) (fun _ _ => mem_univ _) _
    _ = ∑ b : V, colorWeight a b • F b := by
      apply sum_congr rfl
      intro b _
      have e : (∑ x ∈ univ.filter (fun x => c x=b), F (c x)) =
          ∑ _x ∈ univ.filter (fun x => c x=b), F b :=
        sum_congr rfl (fun x hx => congrArg F (mem_filter.mp hx).2)
      rw [e,sum_const]
      congr 1
      exact direction_fiber two ha b
    _ = _ := by simp [F,map_sum,MvPolynomial.expand_X,X_pow_eq_monomial]

#print axioms Arxiv.«2607.08630».ProfileCounts.direction_fiber
#print axioms Arxiv.«2607.08630».ProfileCounts.minimum_polynomial

end Arxiv.«2607.08630».ProfileCounts
