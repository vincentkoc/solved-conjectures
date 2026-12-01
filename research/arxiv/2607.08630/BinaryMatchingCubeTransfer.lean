import BinaryMatchingAsymptoticCounts
import BinaryMatchingWitnessCriterion
import Mathlib.Algebra.CharP.Two

/-! Transport from the finite coset model to pairings of the original binary vector space. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08630».ProfileCounts

open Finset MvPolynomial

noncomputable def splitCube (h t : ℕ) : 𝔽₂ (h+t) ≃+ 𝔽₂ h × 𝔽₂ t where
  toEquiv := (finSumFinEquiv.symm.arrowCongr (Equiv.refl (ZMod 2))).trans
    (Equiv.sumArrowEquivProdArrow (Fin h) (Fin t) (ZMod 2))
  map_add' _ _ := rfl

def pushPairing {U W : Type*} (e : U ≃ W) (f : Pairing U) : Pairing W where
  mate z := e (f.mate (e.symm z))
  back z := by simp [f.back (e.symm z)]
  free z he := f.free (e.symm z) (e.injective (he.trans (e.apply_symm_apply z).symm))

def pairingEquiv {U W : Type*} (e : U ≃ W) : Pairing U ≃ Pairing W where
  toFun := pushPairing e
  invFun := pushPairing e.symm
  left_inv f := Pairing.ext (by funext x;simp [pushPairing])
  right_inv f := Pairing.ext (by funext x;simp [pushPairing])

open Classical in
noncomputable def cubeRealizations (h t : ℕ) (a : 𝔽₂ h) (u : 𝔽₂ h →₀ ℕ) :
    Finset (Pairing (𝔽₂ (h+t))) := univ.filter (fun f =>
      (∀ x, ((splitCube h t) (x+f.mate x)).2=0) ∧
      (∑ x, let b := ((splitCube h t) (x+f.mate x)).1
            if b=a then 0 else Finsupp.single b 1) = u)

theorem double_zero (s : ℕ) (x : 𝔽₂ s) : x+x=0 := by
  funext i
  exact CharTwo.add_self_eq_zero (x i)

theorem transfer_cube (h t : ℕ) (a : 𝔽₂ h) (u : 𝔽₂ h →₀ ℕ) :
    (cubeRealizations h t a u).card = (realizations (𝔽₂ t) a u).card := by
  classical
  let e := splitCube h t
  let q := pairingEquiv e.toEquiv
  have eqdir (r s : 𝔽₂ h) : r+s=a ↔ s=r+a := by
    constructor
    · intro he
      rw [←he,← add_assoc,double_zero,zero_add]
    · rintro rfl
      rw [← add_assoc,double_zero,zero_add]
  have eqvert (r s : 𝔽₂ t) : r+s=0 ↔ s=r := by
    rw [← double_zero t r,add_right_inj]
  have negr (r : 𝔽₂ h) : -r=r := neg_eq_iff_add_eq_zero.mpr (double_zero h r)
  have compare (f : Pairing (𝔽₂ (h+t))) :
      f ∈ cubeRealizations h t a u ↔ q f ∈ realizations (𝔽₂ t) a u := by
    have hz (x : 𝔽₂ (h+t)) : (q f).mate (e x) = e (f.mate x) := by simp [q,e,pairingEquiv,pushPairing]
    simp only [cubeRealizations,realizations,mem_filter,mem_univ,true_and]
    change ((∀ x, (e (x+f.mate x)).2=0) ∧ _) ↔ ((∀ y, ((q f).mate y).2=y.2) ∧ _)
    have same : (∀ x, (e (x+f.mate x)).2=0) ↔ ∀ y, ((q f).mate y).2=y.2 := by
      constructor
      · intro h y
        obtain ⟨x,rfl⟩ := e.surjective y
        rw [hz]
        exact (eqvert _ _).mp (by simpa only [map_add,Prod.snd_add] using h x)
      · intro h x
        rw [map_add,Prod.snd_add,eqvert,← hz]
        exact h _
    rw [same,and_congr_right_iff]
    intro vertical
    unfold horizontalProfile
    rw [← e.toEquiv.sum_comp]
    apply iff_of_eq
    congr 1
    apply sum_congr rfl
    intro x _
    have hh := vertical (e x)
    rw [hz] at hh
    change (if (e (x+f.mate x)).1=a then 0 else Finsupp.single (e (x+f.mate x)).1 1) = _
    have ez : e.toEquiv x=e x := rfl
    simp only [ez,hz,map_add,Prod.fst_add,Prod.ext_iff,hh,and_true,eqdir]
    simp [sub_eq_add_neg,negr,add_comm]
  exact card_bij' (fun f _ => q f) (fun g _ => q.symm g)
    (fun f hf => (compare f).mp hf)
    (fun g hg => (compare _).mpr (by simpa only [q.apply_symm_apply] using hg))
    (fun f _ => q.symm_apply_apply f) (fun g _ => q.apply_symm_apply g)

#print axioms Arxiv.«2607.08630».ProfileCounts.splitCube
#print axioms Arxiv.«2607.08630».ProfileCounts.transfer_cube

end Arxiv.«2607.08630».ProfileCounts
