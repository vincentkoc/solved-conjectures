import ThetaDiagonalFiniteModel

/-! A continuous real profile for the exact divisible diagonal. -/
namespace Arxiv.«2501.03234».ThetaDiagonalProfile
open Set Filter Finset Real ThetaDivisibleDiagonal ThetaReciprocalCutoff ThetaCotangentTriangle
open scoped Topology
noncomputable section

def kernel (x : ℝ) := cos (π*min x 1/2)/sin (π*min x 1/2)
def multiple (x : ℝ) := ∑' k : ℕ,kernel ((2*(k:ℝ)+1)*x)
def profile (x : ℝ) := kernel x*multiple x
def model (x : ℝ) := 4/π^2/x^2*(ThetaDiagonalFiniteModel.c-log x/2)
def defect (x : ℝ) := profile x-model x

theorem vanishes {x : ℝ} (hx : 1≤x) : kernel x=0 := by simp [kernel,min_eq_right hx]

theorem regular {x : ℝ} (hx : 0<x) : ContinuousAt kernel x := by
  unfold kernel
  have h : 0< min x 1 := lt_min hx zero_lt_one
  have hπ : π*min x 1/2<π := by
    nlinarith only [mul_le_mul_of_nonneg_left (min_le_right x 1) pi_pos.le,pi_pos]
  apply ContinuousAt.div (by fun_prop) (by fun_prop)
  exact (sin_pos_of_pos_of_lt_pi (by positivity) hπ).ne'

theorem finite {x : ℝ} (hx : 0<x) {N : ℕ} (hN : 1≤(2*(N:ℝ)+1)*x) :
    multiple x = ∑ k∈range N,kernel ((2*(k:ℝ)+1)*x) := by
  apply tsum_eq_sum;intro k hk
  have h : (N:ℝ)≤k := by exact_mod_cast (by simpa using hk : N≤k)
  exact vanishes (hN.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le))

theorem continuous_profile {x : ℝ} (hx : 0<x) : ContinuousAt profile x := by
  apply (regular hx).mul
  obtain ⟨N,hN⟩ := exists_nat_gt (2/x)
  have hn : 1≤(2*(N:ℝ)+1)*(x/2) := by
    rw [div_lt_iff₀ hx] at hN
    nlinarith only [hN,hx]
  have he : multiple =ᶠ[𝓝 x] (fun z => ∑ k∈range N,kernel ((2*(k:ℝ)+1)*z)) := by
    filter_upwards [lt_mem_nhds (show x/2<x by linarith)] with z hz
    exact finite (by linarith) (hn.trans (mul_le_mul_of_nonneg_left hz.le (by positivity)))
  apply (continuousAt_congr he).2
  apply tendsto_finsetSum (range N)
  intro k _
  exact (regular (x:=(2*(k:ℝ)+1)*x) (by positivity)).tendsto.comp ((continuousAt_const (y:=(2*(k:ℝ)+1))).mul continuousAt_id).tendsto

theorem continuous_defect {x : ℝ} (hx : 0<x) : ContinuousAt defect x := by
  apply (continuous_profile hx).sub
  unfold model
  fun_prop (disch := positivity)

theorem kernel_at {p u : ℕ} (hp : 0<p) (hu : u<p) : kernel ((u:ℝ)/p)=weight p u := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have h : (u:ℝ)/p≤1 := (div_le_one hp').mpr (by exact_mod_cast hu.le)
  unfold kernel
  change _=(tan (π*u/(2*(p:ℝ))))⁻¹
  rw [min_eq_left h,tan_eq_sin_div_cos,inv_div]
  congr 2 <;> ring

theorem profile_at {p u : ℕ} (hu : 0<u) (hup : u<p) :
    profile ((u:ℝ)/p)=weight p u*∑ k∈range (multiplierCount p u),weight p (u*(2*k+1)) := by
  have hp := hu.trans hup
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  rw [profile,kernel_at hp hup]
  congr 1
  unfold multiple
  have he (k : ℕ) : (2*(k:ℝ)+1)*((u:ℝ)/p)=((u*(2*k+1):ℕ):ℝ)/p := by push_cast;ring
  rw [tsum_eq_sum (s:=range (multiplierCount p u)) (fun k hk => ?_)]
  · apply sum_congr rfl;intro k hk
    rw [he,kernel_at hp ((multiplier_mem hu hp).mp hk)]
  · rw [he];apply vanishes
    apply (one_le_div hp').mpr
    exact_mod_cast (le_of_not_gt (fun hh => hk ((multiplier_mem hu hp).mpr hh)))

#print axioms continuous_defect
#print axioms profile_at
end
end Arxiv.«2501.03234».ThetaDiagonalProfile
