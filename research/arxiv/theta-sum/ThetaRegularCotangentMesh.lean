import ThetaCenteredQuadrature
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Second-order midpoint error for the regular part of cotangent. -/
namespace Arxiv.«2501.03234».ThetaRegularCotangentMesh
open Set Filter Finset Real ThetaCenteredQuadrature
open scoped Topology
noncomputable section

def F (x : ℝ) := log (sinc x)
def g (x : ℝ) := cos x/sin x-x⁻¹

theorem derivative {x : ℝ} (h : x∈Ioo 0 π) : deriv F x=g x := by
  have hs := sin_pos_of_pos_of_lt_pi h.1 h.2
  have hd := ((hasDerivAt_sin x).log hs.ne').sub (hasDerivAt_log h.1.ne')
  have he : F =ᶠ[𝓝 x] (fun t => log (sin t)-log t) := by
    filter_upwards [isOpen_Ioo.mem_nhds h] with t ht
    simp [F,sinc_of_ne_zero ht.1.ne',log_div (sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne' ht.1.ne']
  exact (hd.congr_of_eventuallyEq he).deriv

theorem bounded : ∃ C : ℝ,0<C ∧ ∀ t∈Icc 0 (3*π/4),|iteratedDeriv 3 F t|≤C := by
  let I := Icc 0 (3*π/4)
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_Icc (by positivity : 0<3*π/4)
  have hf : ContDiffOn ℝ 3 F I := fun t ht => (regularity ht).contDiffWithinAt
  have hc := (hf.continuousOn_iteratedDerivWithin (m:=3) (le_refl _) hu).abs
  obtain ⟨A,hA⟩ := isCompact_Icc.bddAbove_image hc
  refine ⟨|A|+1,by positivity,?_⟩
  intro t ht
  have he := iteratedDerivWithin_eq_iteratedDeriv hu (regularity ht) ht
  have h := hA (mem_image_of_mem (fun x => |iteratedDerivWithin 3 F I x|) ht)
  change iteratedDerivWithin 3 F I t=iteratedDeriv 3 F t at he
  rw [he] at h
  linarith only [h,le_abs_self A]

theorem mesh : ∃ A : ℝ,0<A ∧ ∀ (m : ℕ) (y : ℝ),0<y → 2*(m:ℝ)*y≤3*π/4 →
    |2*y*∑ k∈range m,g ((2*(k:ℝ)+1)*y)-F (2*m*y)|≤A*y^2 := by
  obtain ⟨C,hC,H⟩ := bounded
  refine ⟨C*π,by positivity,?_⟩
  intro m y hy hlim
  let t (k : ℕ) := 2*(k:ℝ)*y
  let b (k : ℕ) := (2*(k:ℝ)+1)*y
  have hrow (k : ℕ) (hk : k∈range m) :
      |2*y*g (b k)-(F (t (k+1))-F (t k))|≤C*y^3/3 := by
    have hkn : (k:ℝ)+1≤m := by exact_mod_cast (mem_range.mp hk)
    have hl : b k-y=t k := by dsimp [t,b];ring
    have hr : b k+y=t (k+1) := by dsimp [t,b];push_cast;ring
    have h0 : 0≤b k-y := by rw [hl];dsimp [t];positivity
    have hL : b k+y≤3*π/4 := by dsimp [b];nlinarith only [hlim,mul_le_mul_of_nonneg_right hkn hy.le]
    have hb : b k∈Ioo 0 π := ⟨by linarith,by linarith only [hL,hy,pi_pos]⟩
    have h := midpoint (f:=F) hy (fun _ ht => regularity ht) H h0 hL
    rw [hl,hr,derivative hb,abs_sub_comm] at h
    exact h
  have h := (abs_sum_le_sum_abs (fun k => 2*y*g (b k)-(F (t (k+1))-F (t k))) (range m)).trans (sum_le_sum hrow)
  rw [sum_sub_distrib,←mul_sum,sum_range_sub (fun k => F (t k))] at h
  have he : t 0=0 := by simp [t]
  rw [he,show F 0=0 by simp [F],sub_zero] at h
  apply h.trans
  simp only [sum_const,card_range,nsmul_eq_mul]
  have hcy : 0≤C*y^2 := by positivity
  nlinarith only [mul_le_mul_of_nonneg_right hlim hcy,mul_nonneg pi_pos.le hcy]

theorem endpoint {t y : ℝ} (hy : 0≤y) (hsmall : y≤π/4) (hgap : |t-π/2|≤y) :
    |log (sin t)|≤y^2 := by
  have hsq := sq_le_sq.mpr (by simpa only [abs_of_nonneg hy] using hgap : |t-π/2|≤|y|)
  have h := one_sub_sq_div_two_le_cos (x:=t-π/2)
  rw [cos_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_add] at h
  have hy' : y≤1 := by linarith only [hsmall,pi_lt_four]
  have hpos : 1/2≤sin t := by nlinarith only [h,hsq,mul_self_le_mul_self hy hy']
  have hs : 0<sin t := by linarith
  have hneg := log_nonpos hs.le (sin_le_one t)
  rw [abs_of_nonpos hneg]
  have hh := log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [log_inv] at hh
  apply hh.trans
  rw [sub_le_iff_le_add,inv_eq_one_div,div_le_iff₀ hs]
  nlinarith only [h,hsq,mul_le_mul_of_nonneg_right hpos (sq_nonneg y)]

#print axioms mesh
#print axioms endpoint
end
end Arxiv.«2501.03234».ThetaRegularCotangentMesh
