import HosoyaGoldenRotationSpacing

/-! Interval sums of multiples of a golden additive phase. -/
namespace Arxiv.«2211.10788».PrimeRotation
open Real Finset

noncomputable def phase (x : ℝ) := Complex.exp (Complex.I * ((2*π*x:ℝ):ℂ))

theorem phase_unit (x : ℝ) : ‖phase x‖=1 := Complex.norm_exp_I_mul_ofReal _

theorem phase_pow (x : ℝ) (n : ℕ) : (phase x)^n=phase (x*n) := by
  unfold phase
  rw [←Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem phase_sub_int (x : ℝ) (r : ℤ) : phase (x-r)=phase x := by
  unfold phase
  have eq : Complex.I * ((2*π*(x-r):ℝ):ℂ)=Complex.I*((2*π*x:ℝ):ℂ)-(r:ℂ)*(2*π*Complex.I) := by
    push_cast
    ring
  rw [eq,Complex.exp_sub,Complex.exp_int_mul_two_pi_mul_I,div_one]

theorem chord (x : ℝ) : 4*|x-round x| ≤ ‖phase x-1‖ := by
  let y := x-round x
  rw [← phase_sub_int x (round x)]
  change 4*|y|≤ ‖Complex.exp (Complex.I*((2*π*y:ℝ):ℂ))-1‖
  rw [Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*π*y/2=π*y by ring]
  have hy : |y|≤1/2 := abs_sub_round _
  have piabs : |π*y|≤π/2 := by
    rw [abs_mul,abs_of_pos pi_pos]
    linarith [mul_le_mul_of_nonneg_left hy pi_pos.le]
  have sin := mul_abs_le_abs_sin piabs
  rw [abs_mul,abs_of_pos pi_pos,show 2/π*(π*|y|)=2*|y| by field_simp] at sin
  linarith

theorem golden_interval {k M h : ℕ} (hk : 0<k) (hM : 0<M) (hh : 0<h)
    (b : ℤ) (a e : ℕ) :
    ‖∑ i∈Ico a e,(phase (angle k b M))^(h*i)‖ ≤ (M:ℝ)*(3*k+M)*h := by
  let z := phase (angle k b M)
  let C := (M:ℝ)*(3*k+M)*h
  have pos : 0<C := by dsimp [C];positivity
  have paid := scaled_spacing hk hM hh b
  have ch := chord (angle k b M*h)
  rw [←phase_pow] at ch
  change _ ≤ ‖z^h-1‖ at ch
  have cost : 4≤ ‖z^h-1‖*C := by
    have mult := mul_le_mul_of_nonneg_right ch pos.le
    dsimp [C] at mult ⊢
    nlinarith only [paid,mult]
  have nz : z^h≠1 := by intro eq;rw [eq,sub_self,norm_zero,zero_mul] at cost;norm_num at cost
  change ‖∑ i∈Ico a e,z^(h*i)‖ ≤ C
  rcases le_total a e with le | le
  · simp_rw [pow_mul]
    rw [geom_sum_Ico nz le,norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr nz))]
    have un : ‖z‖=1 := phase_unit _
    have bound := norm_sub_le ((z^h)^e) ((z^h)^a)
    simp only [norm_pow,un,one_pow] at bound
    linarith
  · simp [Ico_eq_empty_of_le le,pos.le]

#print axioms golden_interval
end Arxiv.«2211.10788».PrimeRotation
