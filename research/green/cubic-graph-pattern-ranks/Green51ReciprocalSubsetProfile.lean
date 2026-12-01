import Green51CubicPatternProbabilities
import Green51CubicRelationOmissions

/-! # the explicit rank-weighted sum over reciprocal coefficient relations -/

open scoped Pointwise

open Finset Green51FibreBalance Green51TwistedGraphs Green51QuarticGraphs Green51CompressedCubicRows
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Fintype K] [Algebra F K]

theorem subset_bijective : Function.Bijective (subsetForm (I := I)) := by
  classical
  constructor
  · intro A B eq
    ext i
    have vals := LinearMap.congr_fun eq (Pi.single i (1:F))
    simp only [subset_eval,Pi.single_apply] at vals
    by_cases a : i∈A <;> by_cases b : i∈B <;> simp_all
  · intro l
    obtain ⟨S,h⟩ := all_subsets l
    exact ⟨S,h.symm⟩

noncomputable def orderOfImage (u : I → K) (L : K →ₗ[F] (I → K)) (S : Finset I) : ℕ :=
  (univ.image (fun h => ∑ i∈S,(L h) i/u i)).card

theorem scalar_image (u : I → K) (L : K →ₗ[F] (I → K)) (S : Finset I) :
    orderOfImage u L S=2^Module.finrank F (scalarMap ((forms u).comp L) (subsetForm S)).range := by
  classical
  have eq : (⇑(scalarMap ((forms u).comp L) (subsetForm S)))=fun h => ∑ i∈S,(L h) i/u i :=
    funext (shear_coefficient u L S)
  simpa only [orderOfImage,eq] using image_power (scalarMap ((forms u).comp L) (subsetForm S))

noncomputable def explicitProfile (u : I → K) (L : K →ₗ[F] (I → K)) (v : I → F) : ℝ :=
  (∑ S : Finset I,if (∑ i∈S,(u i)⁻¹)=0 then (sign (∑ i∈S,v i):ℝ)/(orderOfImage u L S:ℝ) else 0)/
    (2:ℝ)^Fintype.card I

theorem profile_formula [Fintype (Module.Dual F (I → F))] (u : I → K) (L : K →ₗ[F] (I → K)) (v : I → F) :
    profile ((forms u).comp L) (rightMap u 0 0) v=explicitProfile u L v := by
  classical
  let e := Equiv.ofBijective (subsetForm (I := I)) subset_bijective
  have dual : Fintype.card (Module.Dual F (I → F))=2^Fintype.card I := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card]
    simp
  rw [profile,explicitProfile,dual,Nat.cast_pow,Nat.cast_ofNat,←e.sum_comp]
  congr 1
  apply sum_congr rfl
  intro S _
  change (sign (subsetForm S v):ℝ)*mode ((forms u).comp L) (rightMap u 0 0) (subsetForm S)=_
  rw [subset_eval,mode,right_coefficient,scalar_image,Nat.cast_pow,Nat.cast_ofNat]
  split <;> simp [div_eq_mul_inv]

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.subset_bijective
#print axioms Green51CubicRelationRanks.scalar_image
#print axioms Green51CubicRelationRanks.profile_formula
