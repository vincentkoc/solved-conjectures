import ThetaLocalConductorFactor

/-! An absolutely summable Taylor series after shifting the one negative Fourier mode. -/
namespace Arxiv.«2501.03234».ThetaShiftedEulerSeries
open Finset Filter ThetaLocalConductorFactor
noncomputable section

def coeff (t : ℝ) : ℕ → ℝ
  | 0 => -t/((t-1)*(t^2-1))
  | n+1 => ((n:ℝ)+1+1/(t^2-1))/t^n

def localValue (t : ℝ) (z : ℂ) :=
    (1+(((t:ℂ)+1)-(t:ℂ)*z⁻¹-z)/(((t:ℂ)-1)*((t:ℂ)^2-1)))/(1-z/t)^2
def term (t : ℝ) (z : ℂ) (n : ℕ) := (coeff t n:ℂ)*z^n
def trunc (t : ℝ) (z : ℂ) (B : ℕ) := ∑ n∈range B,term t z n

theorem summable {t : ℝ} (ht : 1<t) : Summable (fun n => |coeff t n|) := by
  have ht₀ : 0<t := by linarith
  have h₂ : 0<t^2-1 := by nlinarith
  have hr : ‖(1/t:ℝ)‖<1 := by rw [Real.norm_eq_abs,abs_of_pos (by positivity)];exact (div_lt_one ht₀).mpr ht
  have h := ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).add
    ((hasSum_geometric_of_norm_lt_one hr).mul_left (1/(t^2-1)))).summable
  apply (summable_nat_add_iff 1).mp
  apply h.congr
  intro n
  simp only [coeff,Nat.choose_one_right,Nat.cast_add,Nat.cast_one,one_div,inv_pow]
  rw [abs_of_nonneg (by positivity)]
  ring

theorem point_norm {t : ℝ} {z : ℂ} (hz : ‖z‖=1) (n : ℕ) : ‖term t z n‖=|coeff t n| := by
  simp [term,norm_mul,norm_pow,hz,Complex.norm_real,Real.norm_eq_abs]

theorem l2 {t : ℝ} (ht : 1<t) : Summable (fun n => coeff t n^2) := by
  let a := fun n => |coeff t n|
  have H := summable ht
  refine (H.mul_left (∑' n,a n)).of_nonneg_of_le (fun n => sq_nonneg _) fun n => ?_
  have h : a n ≤ ∑' j,a j := H.le_tsum n (fun _ _ => abs_nonneg _)
  simpa [a,sq] using mul_le_mul_of_nonneg_right h (abs_nonneg (coeff t n))

theorem energy {t : ℝ} (ht : 1<t) : ∑' n,coeff t n^2=factor t := by
  rw [(l2 ht).tsum_eq_zero_add]
  simpa only [coeff,neg_div,neg_sq] using coefficients ht

theorem series {t : ℝ} (ht : 1<t) {z : ℂ} (hz : ‖z‖=1) : ∑' n,term t z n=z*localValue t z := by
  have hs : Summable (fun n => term t z n) := (summable ht).of_norm_bounded (fun n => (point_norm hz n).le)
  have hn : z≠0 := by intro h; simp [h] at hz
  rw [hs.tsum_eq_zero_add]
  change _=z*((1+_)/_)
  calc
    _ = -(t:ℂ)/(((t:ℂ)-1)*((t:ℂ)^2-1)) +
      z*(∑' n : ℕ,((n:ℂ)+1+1/((t:ℂ)^2-1))*(z/t)^n) := by
      rw [←tsum_mul_left]
      congr 1
      · simp [term,coeff]
      · apply tsum_congr;intro n
        simp [term,coeff,div_pow,pow_succ]
        ring
    _ = _ := by
      rw [←odd_expansion ht hz,mul_add]
      congr 1
      field_simp

theorem uniform {t : ℝ} (ht : 1<t) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ z : ℂ,‖z‖=1 → ‖trunc t z B-z*localValue t z‖≤ε := by
  filter_upwards [(tendsto_sum_nat_add (fun n => |coeff t n|)).eventually_lt_const he] with B hB
  intro z hz
  have H := summable ht
  have hs : Summable (fun n => term t z n) := H.of_norm_bounded (fun n => (point_norm hz n).le)
  rw [norm_sub_rev,←series ht hz,←hs.sum_add_tsum_nat_add B,trunc,add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (f:=fun n : ℕ => term t z (n+B))
    (by simpa only [point_norm hz] using (summable_nat_add_iff B).mpr H)).trans
      (by simpa only [point_norm hz] using hB.le)

#print axioms summable
#print axioms energy
#print axioms series
#print axioms uniform
end
end Arxiv.«2501.03234».ThetaShiftedEulerSeries
