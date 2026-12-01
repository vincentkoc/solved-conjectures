import Green51CubicExceptionalLeadingRows
import Green51CubicFixedMatrixLaw

/-! # the exact rate for every typical family of leading coefficients -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51QuarticGraphs Green51PowerOrbitOptima
open Green51EvenRelationCovers Green51CubicRelationRanks
open scoped Classical

namespace Green51CubicMatrixProfile

variable {I K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem ordinary_leading (a : I → Kˣ) (good : a∉leadingException I K) (i₀ : I) :
    let B := rightMap (fun i => (a i:K)) 0 0
    Function.Injective B ∧ (fun _ : I => (1:F))∉B.range := by
  let B := rightMap (fun i => (a i:K)) 0 0
  have exclude (t : K) (nt : t≠0) (c : F) (eq : B t=fun _ => c) : False := by
    apply good
    apply mem_filter.mpr
    refine ⟨mem_univ _,t,nt,c,?_⟩
    intro i
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have h := congrFun eq i
    change Algebra.trace F K ((t+0*0+0*0^2)/(a i:K))=c at h
    simpa using h
  constructor
  · intro t s eq
    by_contra ne
    apply exclude (t-s) (sub_ne_zero.mpr ne) 0
    rw [map_sub,eq,sub_self]
    rfl
  · rintro ⟨t,ht⟩
    by_cases z : t=0
    · subst t
      have h := congrFun ht i₀
      change B 0 i₀ = 1 at h
      rw [map_zero] at h
      exact zero_ne_one h
    · exact exclude t z 1 ht

theorem quotient_dimension {m : ℕ} (dim : finrank F K=m) (a : I → Kˣ)
    (good : a∉leadingException I K) (i₀ : I) :
    finrank F ((I → F) ⧸ (rightMap (fun i => (a i:K)) 0 0).range)=Fintype.card I-m := by
  let B := rightMap (fun i => (a i:K)) 0 0
  have rank : finrank F B.range=m := (LinearMap.finrank_range_of_inj (ordinary_leading a good i₀).1).trans dim
  have h := Submodule.finrank_quotient_add_finrank B.range
  rw [rank,finrank_pi] at h
  change finrank F ((I → F) ⧸ B.range)=_
  simpa using (Nat.eq_sub_of_add_eq h)

theorem typical_even {m : ℕ} (hm : 2 ≤ m) (dim : finrank F K=m) (ev : Even m)
    (a : I → Kˣ) (z : I → K) (e : ℕ) (good : a∉leadingException I K) (i₀ : I)
    (full : ∀ s : K,s≠0 ↔ s∈orbit K (2^(e+m)-3)) :
    shearRate (fun i => (a i:K)) z e=missed m (Fintype.card I-m) := by
  have notin := (ordinary_leading a good i₀).2
  rw [←even_target (K := K) dim ev] at notin
  rw [←quotient_dimension dim a good i₀]
  exact (shear_law hm dim _ z (fun i => (a i).ne_zero) e full).1 notin

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.ordinary_leading
#print axioms Green51CubicMatrixProfile.quotient_dimension
#print axioms Green51CubicMatrixProfile.typical_even
