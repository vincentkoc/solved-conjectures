import BinaryMatchingLeadingCoefficient

/-! Count matchings on the entire product that realize a horizontal direction profile. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

variable {V I : Type*} [AddCommGroup V] [Fintype V] [Fintype I]

open Classical in
noncomputable def horizontalProfile (a : V) (f : Pairing (V × I)) : V →₀ ℕ :=
  ∑ z, if f.mate z = (z.1+a,z.2) then 0 else Finsupp.single ((f.mate z).1-z.1) 1

open Classical in
noncomputable def realizations (I : Type*) [Fintype I] (a : V) (u : V →₀ ℕ) :
    Finset (Pairing (V × I)) :=
  univ.filter (fun f => (∀ z, (f.mate z).2=z.2) ∧ horizontalProfile a f=u)

theorem product_profile (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (f : I → Pairing V) :
    horizontalProfile a (productPairing f) = ∑ i, directionProfile (f i) (translate two ha) := by
  classical
  rw [horizontalProfile,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro i _
  unfold directionProfile moved
  rw [sum_filter]
  apply sum_congr rfl
  intro z _
  by_cases h : (f i).mate z=z+a <;> simp [h,translate,productPairing]

theorem realization_count (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (u : V →₀ ℕ) :
    (realizations I a u).card =
      coeff u ((localPolynomial (fun f : Pairing V => directionProfile f (translate two ha)))^(Fintype.card I)) := by
  classical
  let e := Fintype.equivFin I
  rw [profile_coefficient]
  let E := fiberEquiv I V
  let loc (f : Pairing (V × I)) (h : ∀ z, (f.mate z).2=z.2) := E.symm ⟨f,h⟩
  have recon (f : Pairing (V × I)) (h : ∀ z, (f.mate z).2=z.2) : productPairing (loc f h)=f :=
    congrArg Subtype.val (E.apply_symm_apply ⟨f,h⟩)
  refine card_bij' (fun f hf j => loc f (mem_filter.mp hf).2.1 (e.symm j))
    (fun g _ => productPairing (fun i => g (e i))) ?_ ?_ ?_ ?_
  · intro f hf
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := (mem_filter.mp hf).2
    have eq := product_profile two ha (loc f h.1)
    rw [recon] at eq
    change (∑ j, directionProfile (loc f h.1 (e.symm j)) (translate two ha))=u
    rw [Equiv.sum_comp e.symm (fun i => directionProfile (loc f h.1 i) (translate two ha)),←eq,h.2]
  · intro g hg
    apply mem_filter.mpr
    refine ⟨mem_univ _,(fun _ => rfl),?_⟩
    rw [product_profile two ha,Equiv.sum_comp e (fun j => directionProfile (g j) (translate two ha))]
    exact (mem_filter.mp hg).2
  · intro f hf
    simpa using recon f (mem_filter.mp hf).2.1
  · intro g hg
    funext j
    change g (e (e.symm j)) = g j
    rw [e.apply_symm_apply]

theorem original_binomial (two : ∀ v : V, v+v=0) {a : V} (ha : a ≠ 0) (u : V →₀ ℕ) :
    let g := translate two ha
    let w := fun f : Pairing V => directionProfile f g
    (realizations I a u).card = ∑ j ∈ range (u.degree/4+1),
      (Fintype.card I).choose j * coeff u ((activePolynomial w g)^j) := by
  let g := translate two ha
  let w := fun f : Pairing V => directionProfile f g
  have high (x : Pairing V) (hx : x≠g) : 4 ≤ (w x).degree := by
    change 4 ≤ (directionProfile x g).degree
    rw [degree_profile]
    exact four_le_moved hx
  exact (realization_count (I:=I) two ha u).trans (binomial_profile w g (base_weight g) high u _)

#print axioms Arxiv.«2607.08630».ProfileCounts.product_profile
#print axioms Arxiv.«2607.08630».ProfileCounts.realization_count
#print axioms Arxiv.«2607.08630».ProfileCounts.original_binomial

end Arxiv.«2607.08630».ProfileCounts
