import ThetaHardyBoundaryScales
import ThetaHardyMovingBudget

/-! Bounds for the two threshold errors and the number of deleted labels. -/
noncomputable section
open Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundaryErrors
open ThetaHardyThinPairs ThetaHardyBoundaryScales ThetaHardyTotalLabelWeight
open ThetaHardyExtremeCutoff
open ThetaOddHyperbolaCount (scale)

def err (p H b : ℕ) : ℝ := allowance (b*H) (width H)*H/p

theorem vanishing {ι : Type*} {l : Filter ι} {p H : ι → ℕ} {rho : ℝ}
    (P : Tendsto p l atTop) (G : Tendsto H l atTop)
    (r : Tendsto (fun i => (H i:ℝ)/(p i).sqrt) l (𝓝 rho)) (b : ℕ) :
    Tendsto (fun i => err (p i) (H i) b) l (𝓝 0) ∧
    Tendsto (fun i => 2*(b:ℝ)*H i*width (H i)/scale (H i)) l (𝓝 0) := by
  obtain ⟨_,q,t,_⟩ := products P r
  have K := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (slow.1.comp G)
  have j := ((q.const_mul (4*(b:ℝ))).div_atTop K).add (t.const_mul 2)
  simp only [mul_zero,add_zero] at j
  refine ⟨j.congr ?_,?_⟩
  · intro i
    simp only [err,allowance,Nat.cast_mul,Function.comp_apply,div_eq_mul_inv]
    ring
  · have S := (slow.2.comp G).const_mul (2*(b:ℝ))
    rw [mul_zero] at S
    apply S.congr'
    filter_upwards [G.eventually_gt_atTop 0] with i hi
    change 2*(b:ℝ)*((width (H i):ℝ)/logScale (H i))=_
    unfold scale logScale
    field_simp [Nat.cast_ne_zero.mpr hi.ne']

theorem coarse {p H b : ℕ} (pp : 0<p) (h : 0<H) (k : 0<b)
    (z : (cost p:ℝ)*H/p+1/(b:ℝ)≤1) :
    (cost p:ℝ)+(p:ℝ)/(b*H+1:ℕ)≤(p:ℝ)/H := by
  have P : (0:ℝ)<p := Nat.cast_pos.mpr pp
  have G : (0:ℝ)<H := Nat.cast_pos.mpr h
  have B : (0:ℝ)<b := Nat.cast_pos.mpr k
  have hb : 0<(b:ℝ)*H := mul_pos B G
  have j := div_le_div_of_nonneg_left P.le hb (show (b:ℝ)*H≤(b*H+1:ℕ) by push_cast;linarith)
  apply (add_le_add (le_refl (cost p:ℝ)) j).trans
  field_simp at z ⊢
  nlinarith only [z]

#print axioms vanishing
#print axioms coarse
end Arxiv.«2501.03234».ThetaHardyBoundaryErrors
