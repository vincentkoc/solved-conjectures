import Erdos722NonlinearPlaneQuotients

/-! # A linear or common-direction alternative for local index-four Latin periods -/
namespace Erdos722.PlaneSpectrum
open FourPoint IndexTwoMotions LatinFillings
open scoped Classical
noncomputable section

theorem factor_defect (q : Quasigroup) (P : Word →+ Fibre) (onto : Function.Surjective P)
    (ker : ∀ x,P x=0 → Period q x) :
    ∃ f : Fibre → Fibre,f 0=0 ∧ ∀ x,defect q x=defect q 0+f (P x) := by
  choose r hr using onto
  have same {x y : Word} (h : P x=P y) : defect q x=defect q y := by
    have cut := ker (x-y) (by rw [map_sub,h,sub_self])
    have atY := cut y
    rwa [show y+(x-y)=x by abel] at atY
  let f (t : Fibre) := defect q (r t)-defect q 0
  refine ⟨f,?_,?_⟩
  · change defect q (r 0)-defect q 0=0
    exact sub_eq_zero.mpr (same ((hr 0).trans P.map_zero.symm))
  · intro x
    change defect q x=defect q 0+(defect q (r (P x))-defect q 0)
    rw [add_comm (defect q 0),sub_add_cancel]
    exact same (hr (P x)).symm

/-- Every rank-two local cut either has affine defect or kills the same nonzero fibre
translation at each of the three input sites. The hypothesis allows further periods. -/
theorem linear_or_common (q : Quasigroup) (P : Word →+ Fibre) (onto : Function.Surjective P)
    (ker : ∀ x,P x=0 → Period q x) :
    (∃ L : Fibre →+ Fibre,∀ x,defect q x=defect q 0+L (P x)) ∨
      (∃ v : Fibre,v≠0 ∧ ∀ j : Fin 3,P (Pi.single j v)=0) := by
  obtain ⟨f,h0,eq⟩ := factor_defect q P onto ker
  by_cases twist : twistVector f=0
  · left
    have lin := (zero_twist_iff_additive _ _ _).mp twist
    have repr := normalized_quotient f h0
    refine ⟨⟨⟨f,h0⟩,?_⟩,eq⟩
    simpa only [←repr] using lin
  · exact Or.inr ⟨_,twist,quotient_kills_twist q P onto f h0 eq⟩

#print axioms factor_defect
#print axioms linear_or_common
end
end Erdos722.PlaneSpectrum
