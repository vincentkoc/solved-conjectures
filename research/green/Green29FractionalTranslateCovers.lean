import Green29WeightedCoverRounding
import FormalConjectures.GreensOpenProblems.«29»

/-! Fractional covering by left translates of a symmetric finite set. -/

namespace Green29FractionalTranslateCovers

open Finset Green29WeightedCoverRounding
open scoped Pointwise

variable {G : Type*} [Group G] [DecidableEq G]

/-- A probability distribution on finitely many left translates. Every
point of the square lies in a translate with probability at least `1/K`. -/
structure Cover (K : ℝ) (A : Finset G) : Prop where
  identity : 1 ∈ A
  symmetric : A⁻¹=A
  translates : ∃ F : Finset G, ∃ w : F → ℝ, (∀ j, 0 ≤ w j) ∧ (∑ j, w j=1) ∧
    Heavy (A^2) (fun x (j : F) => (j.val)⁻¹*x ∈ A) w K⁻¹

/-- Choosing a translate uniformly in an ordinary cover gives a fractional cover. -/
theorem of_approx {K : ℝ} {A : Finset G} (approx : IsApproximateSubgroup K (A : Set G)) :
    Cover K A := by
  classical
  obtain ⟨F,size,covered⟩ := approx.sq_covBySMul
  have available (x : G) (hx : x ∈ A^2) : ∃ j : F, (j.val)⁻¹*x ∈ A := by
    have mem : x ∈ (A : Set G)^2 := by simpa only [←Finset.coe_pow,Finset.mem_coe] using hx
    obtain ⟨g,hg,a,ha,eq⟩ := covered mem
    exact ⟨⟨g,hg⟩,by simpa [←eq,smul_eq_mul] using ha⟩
  have one := approx.one_mem
  obtain ⟨j,_⟩ := available 1 (Finset.one_mem_pow one)
  have pos : 0 < (F.card:ℝ) := by exact_mod_cast (card_pos.mpr ⟨j.val,j.property⟩)
  refine ⟨one,?_,F,(fun _ => (F.card:ℝ)⁻¹),fun _ => inv_nonneg.mpr pos.le,?_,?_⟩
  · apply Finset.coe_injective
    simpa using approx.inv_eq_self
  · simp [ne_of_gt pos]
  · intro x hx
    obtain ⟨i,hi⟩ := available x hx
    have h := single_le_sum (s := (univ : Finset F))
      (f := fun j => if (j.val)⁻¹*x ∈ A then (F.card:ℝ)⁻¹ else 0)
      (fun j _ => by split <;> positivity) (mem_univ i)
    exact (inv_anti₀ pos size).trans (by simpa [hi] using h)

end Green29FractionalTranslateCovers

#print axioms Green29FractionalTranslateCovers.Cover
#print axioms Green29FractionalTranslateCovers.of_approx
