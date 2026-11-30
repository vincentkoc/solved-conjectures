import CunninghamJonesRootMaskPacking
import Mathlib.FieldTheory.Minpoly.IsConjRoot

/-! A dyadic root partition is determined by its set of local minimal polynomials. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial Finset
open scoped Polynomial Classical

noncomputable abbrev localPoly (z : Dyadic) := minpoly ℚ_[2] z

theorem conjugate_norm {x y : Dyadic} (h : localPoly x=localPoly y) (A : ℤ[X]) :
    ‖atRoot x A‖=‖atRoot y A‖ := by
  obtain ⟨σ,hσ⟩ := isConjRoot_iff_exists_algEquiv.mp (show IsConjRoot ℚ_[2] y x from h.symm)
  have map : σ (atRoot x A)=atRoot y A := by
    induction A using Polynomial.induction_on' with
    | add U V ih jh => simp only [map_add,ih,jh]
    | monomial n k =>
      change σ (eval₂ (Int.castRingHom Dyadic) x (monomial n k))=eval₂ (Int.castRingHom Dyadic) y (monomial n k)
      simp [eval₂_monomial,hσ]
  rw [←map,←PadicAlgCl.spectralNorm_eq,←PadicAlgCl.spectralNorm_eq]
  exact spectralNorm_eq_of_equiv σ _

noncomputable def localFactors (j : ℕ) : Finset ℚ_[2][X] := (model j).roots.toFinset.image localPoly

noncomputable def FactorPair.localMask {t j : ℕ} (p : FactorPair t j) (e : ℕ) :=
  (p.mask e).image localPoly

theorem localMask_recover {t j : ℕ} (p : FactorPair t j) (e : ℕ) :
    p.mask e=(model j).roots.toFinset.filter (fun z => localPoly z∈p.localMask e) := by
  ext x
  simp only [FactorPair.mask,FactorPair.localMask,mem_filter,mem_image]
  constructor
  · intro h
    exact ⟨h.1,x,h,rfl⟩
  · rintro ⟨root,y,⟨_,large⟩,same⟩
    exact ⟨root,(conjugate_norm same p.left) ▸ large⟩

theorem distinct_localMasks {t u j e : ℕ} (hj : 0<j) (ht : bad t j) (hu : bad u j)
    (p : FactorPair t j) (q : FactorPair u j) (good : ¬(2:ℤ)^e∣limitDiscriminant j)
    (lt : t<u) (late : initial j e≤t) (near : 4*(j+1)*(u-t)<t)
    (degree : p.left.natDegree=q.left.natDegree) : p.localMask e≠q.localMask e := by
  intro eq
  apply distinct_masks hj ht hu p q good lt late near degree
  rw [localMask_recover p,localMask_recover q,eq]

#print axioms conjugate_norm
#print axioms localMask_recover
#print axioms distinct_localMasks
end CunninghamChain.JonesFactorCounting
