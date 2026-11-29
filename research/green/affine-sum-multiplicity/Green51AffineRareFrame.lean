import Green51AffineRareDifferences
import Green51CosetThreshold

/-! # A basis of low-influence directions from the absence of affine hyperplanes -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Module
open scoped Classical Pointwise
namespace Green51AffinePopularity

def hasLevel {n : ℕ} (A : Finset (Cube n)) (m : ℕ) : Prop :=
  ∃ (f : Cube n →ₗ[ZMod 2] ZMod 2) (y : Cube n), ∀ x, f x=f y → m < (representatives A x).card

theorem full_span {n m : ℕ} {A : Finset (Cube n)} (bad : ¬hasLevel A m) (v : Cube n) :
    Submodule.span (ZMod 2) ((fun x => v+x) '' {x | (representatives A x).card ≤ m})=⊤ := by
  by_contra proper
  obtain ⟨f,non,zero⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr proper)
  obtain ⟨y,other⟩ : ∃ y, f y≠f v := by
    by_contra! no
    apply non
    apply LinearMap.ext
    intro x
    exact (no x).trans ((no 0).symm.trans f.map_zero)
  apply bad
  refine ⟨f,y,fun x hx => ?_⟩
  by_contra! low
  have h := zero (Submodule.subset_span (Set.mem_image_of_mem (fun z => v+z) low))
  have sum : f v+f x=0 := by simpa only [LinearMap.mem_ker,map_add] using h
  have self := ZModModule.add_self (f v)
  exact other (hx ▸ add_left_cancel (sum.trans self.symm))

theorem rare_basis {n m : ℕ} {A : Finset (Cube n)} (bad : ¬hasLevel A m) :
    ∃ (v : Cube n) (B : Module.Basis (Fin n) (ZMod 2) (Cube n)),
      (representatives A v).card ≤ m ∧ ∀ i, (representatives A (v+B i)).card ≤ m := by
  obtain ⟨v,hv⟩ : ∃ v,(representatives A v).card ≤ m := by
    by_contra! no
    exact bad ⟨0,0,fun x _ => no x⟩
  let S := (fun x : Cube n => v+x) '' {x | (representatives A x).card ≤ m}
  obtain ⟨I,sub,span,lin⟩ := exists_linearIndependent (ZMod 2) S
  letI : Fintype I := Fintype.ofFinite I
  have top : Submodule.span (ZMod 2) (Set.range (fun x:I => x.val))=⊤ := by
    simpa only [Subtype.range_coe] using span.trans (full_span bad v)
  let base := Module.Basis.mk lin top.ge
  have size : Fintype.card I=n := by rw [←Module.finrank_eq_card_basis base];exact finrank_fin_fun ..
  let e := Fintype.equivFinOfCardEq size
  refine ⟨v,base.reindex e,hv,fun i => ?_⟩
  obtain ⟨z,hz,eq⟩ := sub (e.symm i).property
  have val : base.reindex e i = (e.symm i).val := by simp [base,Module.Basis.mk_apply]
  rw [val,←eq,←add_assoc,ZModModule.add_self,zero_add]
  exact hz

theorem influences_from_failure {n m : ℕ} {A : Finset (Cube n)} (half : 2^n ≤ 2*A.card)
    (bad : ¬hasLevel A m) :
    ∃ B : Module.Basis (Fin n) (ZMod 2) (Cube n), ∀ i,(boundary A (B i)).card ≤ 4*m := by
  obtain ⟨v,B,hv,rare⟩ := rare_basis bad
  refine ⟨B,fun i => ?_⟩
  simpa only [←add_assoc,ZModModule.add_self,zero_add] using two_rare A half hv (rare i)

end Green51AffinePopularity

#print axioms Green51AffinePopularity.hasLevel
#print axioms Green51AffinePopularity.full_span
#print axioms Green51AffinePopularity.rare_basis
#print axioms Green51AffinePopularity.influences_from_failure
