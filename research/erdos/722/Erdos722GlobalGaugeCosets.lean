import Erdos722ThreeSiteFibreInterpolation
import Erdos722UniqueMotionGauge
import Erdos722AffineLatinFillings
import Erdos722ExactFixedProduct

/-! # Site gauges and offset cosets on all base quadruples -/
namespace Erdos722.MaximalMotions
open Equiv Finset QuadCompletion FourPoint LatinFillings PathTransport
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev Gauge (d : ℕ) := Cube d → (Fibre ≃+ Fibre)

def sumAt (g : Gauge d) (B : (cubeRule d).blocks) (v : Assignment) : Fibre :=
  ∑ j, (g (siteOrder d B j).val).symm (v j)

def cosets (g : Gauge d) (u : BlockOffsets (cubeRule d)) : AllFillings d :=
  fun B => affineCube (fun j => symbols.symm.trans (g (siteOrder d B j).val).symm.toEquiv) (u B)

theorem accepts_coset (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : (cubeRule d).blocks) (v : Assignment) :
    accepts (cosets g u B) v ↔ sumAt g B v=u B := by
  change graph (affineCube _ _) _ ↔ _
  rw [affine_graph]
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

theorem sumAt_add (g : Gauge d) (B : (cubeRule d).blocks) (v w : Assignment) :
    sumAt g B (v+w)=sumAt g B v+sumAt g B w := by
  simp only [sumAt,Pi.add_apply,map_add,sum_add_distrib]

private theorem block_sum (B : (cubeRule d).blocks) (u : Cube d → Fibre) :
    (∑ j, u (siteOrder d B j).val)=blockGradient (cubeRule d) u B := by
  calc
    _ = ∑ j : B.val, u j.val := (siteOrder d B).sum_comp (fun j => u j.val)
    _ = _ := by change ∑ i ∈ B.val.attach, u i.val = _; rw [sum_attach]; rfl

theorem sumAt_section (g : Gauge d) (B : (cubeRule d).blocks) (t : Cube d → Fibre) :
    sumAt g B (localShift t B)=blockGradient (cubeRule d) (fun x => (g x).symm (t x)) B :=
  block_sum B (fun x => (g x).symm (t x))

theorem coset_motions (g : Gauge d) (u : BlockOffsets (cubeRule d)) (M : Matching (Cube d))
    (t : Cube d → Fibre) : Preserves M t (cosets g u) ↔ Gauged g t := by
  let f (x : Cube d) := (g x).symm (t x)
  have ker : (blockGradient (cubeRule d) f=0) ↔ Offset (cubeRule d) f := by
    change f∈(blockGradient (cubeRule d)).ker ↔ f∈shifts (cubeRule d)
    rw [gradient_kernel]
  have param : Gauged g t ↔ Offset (cubeRule d) f := by
    constructor
    · rintro ⟨l,hl,e⟩
      exact (show l=f from funext fun x => ((g x).symm_apply_eq.mpr (e x)).symm) ▸ hl
    · intro h
      exact ⟨f,h,fun x => ((g x).apply_symm_apply (t x)).symm⟩
  rw [preserves_iff_local,param,←ker]
  constructor
  · intro h
    funext B
    obtain ⟨v,hv⟩ := accepted_exists (cosets g u B)
    have both := (accepts_coset g u B _).mp (h B v hv)
    rw [sumAt_add,(accepts_coset g u B v).mp hv,sumAt_section] at both
    exact add_left_cancel (both.trans (add_zero _).symm)
  · intro h B v hv
    apply (accepts_coset g u B _).mpr
    rw [sumAt_add,sumAt_section,show blockGradient (cubeRule d) f B=0 from congrFun h B,add_zero]
    exact (accepts_coset g u B v).mp hv

#print axioms accepts_coset
#print axioms sumAt_add
#print axioms sumAt_section
#print axioms coset_motions
end
end Erdos722.MaximalMotions
