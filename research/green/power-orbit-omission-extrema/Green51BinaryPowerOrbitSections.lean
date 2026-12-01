import Green51BinaryPowerOrbitFibres
import Green51OrbitSectionMinimum

/-! # factoring multiplicity out of the least subspace intersection -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51PowerOrbitOptima

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def sectionSet (j : ℕ) (U : Submodule F K) : Finset K := (orbit K j).filter (·∈U)

theorem rows_units (P : K → K) (U : Submodule F K) :
    (rows P U).card=(univ.filter (fun h : Kˣ => P (h:K)∈U)).card := by
  classical
  refine card_bij' (s := rows P U) (t := univ.filter (fun h : Kˣ => P (h:K)∈U))
    (fun h mem => Units.mk0 h (mem_filter.mp mem).2.1) (fun h _ => (h:K)) ?_ ?_ ?_ ?_
  · intro h ins;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ins).2.2⟩
  · intro h ins
    change (h:K)∈univ.filter (fun x : K => x≠0 ∧ P x∈U)
    exact mem_filter.mpr ⟨mem_univ _,h.ne_zero,(mem_filter.mp ins).2⟩
  · intro h ins;rfl
  · intro h ins;exact Units.ext rfl

theorem section_count {j : ℕ} (pj : 0 < j) (U : Submodule F K) :
    (rows (·^j) U).card=(sectionSet j U).card*j.gcd (Fintype.card K-1) := by
  classical
  let P := fun h : Kˣ => (h:K)^j
  have fibres := sum_card_fiberwise_eq_card_filter (univ : Finset Kˣ) (sectionSet j U) P
  have eq : univ.filter (fun h : Kˣ => P h∈sectionSet j U)=univ.filter (fun h : Kˣ => P h∈U) := by
    ext h
    have present : P h∈orbit K j := mem_image_of_mem _ (mem_univ h)
    simp [sectionSet,present]
  rw [rows_units,←eq,←fibres]
  calc _ = ∑ _∈sectionSet j U,j.gcd (Fintype.card K-1) := by
         apply sum_congr rfl
         intro y ins;exact orbit_fibres K pj (mem_filter.mp ins).1
       _ = _ := by simp

variable (K)

theorem candidate_sections (j k : ℕ) :
    ∃ n : ℕ,∃ U : Submodule F K,Module.finrank F (K ⧸ U) ≤ k ∧ (sectionSet j U).card=n := by
  refine ⟨_,⊤,?_,rfl⟩
  have rank := Submodule.finrank_quotient_add_finrank (⊤ : Submodule F K)
  rw [finrank_top] at rank
  omega

noncomputable def bestSection (j k : ℕ) : ℕ := Nat.find (candidate_sections K j k)

theorem best_factor {j : ℕ} (pj : 0 < j) (k : ℕ) :
    bestRows (fun h : K => h^j) k=bestSection K j k*j.gcd (Fintype.card K-1) := by
  obtain ⟨U,cap,eq⟩ := Nat.find_spec (candidate_sections K j k)
  obtain ⟨V,le,hv⟩ := best_attained (fun h : K => h^j) k
  apply le_antisymm
  · have small := best_le (fun h : K => h^j) k U cap
    rwa [section_count pj,eq] at small
  · have bound : bestSection K j k ≤ (sectionSet j V).card := Nat.find_min' (candidate_sections K j k) ⟨V,le,rfl⟩
    rw [←hv,section_count pj]
    exact Nat.mul_le_mul_right _ bound

end Green51PowerOrbitOptima

#print axioms Green51PowerOrbitOptima.rows_units
#print axioms Green51PowerOrbitOptima.section_count
#print axioms Green51PowerOrbitOptima.candidate_sections
#print axioms Green51PowerOrbitOptima.best_factor
