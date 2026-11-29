import Mathlib

/-! A common Taylor estimate compares characteristic functions of finite
weighted samples through their real moments, including the remainder. -/
namespace CunninghamChain.OrbitMoments
open Finset Complex
open scoped Classical
noncomputable section

def phase (u : ℝ) : ℂ := Complex.exp (Complex.I*(u:ℂ))
def coeff (n : ℕ) : ℂ := Complex.I^n/(n.factorial:ℂ)
def ImaginaryTaylor : Prop := ∀ u : ℝ,∀ n : ℕ,
  ‖phase u-∑ j∈range n,coeff j*(u:ℂ)^j‖ ≤ |u|^n/(n.factorial:ℝ)

def moment {A : Type*} [Fintype A] (w X : A→ℝ) (j : ℕ) := ∑ a,w a*(X a)^j
def transform {A : Type*} [Fintype A] (w X : A→ℝ) := ∑ a,(w a:ℂ)*phase (X a)

theorem phase_norm (u : ℝ) : ‖phase u‖=1 := by simp [phase,Complex.norm_exp]

theorem phase_lipschitz (u v : ℝ) : ‖phase u-phase v‖≤|u-v| := by
  have eq : phase u-phase v=phase v*(phase (u-v)-1) := by
    rw [mul_sub,mul_one,phase,phase,phase,←Complex.exp_add]
    push_cast
    ring_nf
  rw [eq,norm_mul,phase_norm,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem weighted_norm {A : Type*} [Fintype A] (w : A→ℝ) (wp : ∀ a,0≤w a) (f : A→ℂ) :
    ‖∑ a,(w a:ℂ)*f a‖≤∑ a,w a*‖f a‖ := by
  apply (norm_sum_le ..).trans
  apply sum_le_sum
  intro a _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (wp a)]

theorem transform_taylor {A : Type*} [Fintype A] (tay : ImaginaryTaylor) (w X : A→ℝ)
    (wp : ∀ a,0≤w a) (K : ℕ) :
    ‖transform w X-∑ j∈range (2*K),coeff j*(moment w X j:ℂ)‖≤
      moment w X (2*K)/((2*K).factorial:ℝ) := by
  let poly (u : ℝ) := ∑ j∈range (2*K),coeff j*(u:ℂ)^j
  have eq : (∑ j∈range (2*K),coeff j*(moment w X j:ℂ))=∑ a,(w a:ℂ)*poly (X a) := by
    simp only [moment,poly,Complex.ofReal_sum,Complex.ofReal_mul,Complex.ofReal_pow,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro j _
    ring
  rw [eq,transform,←sum_sub_distrib]
  simp_rw [←mul_sub]
  apply (weighted_norm w wp _).trans
  rw [moment,sum_div]
  apply sum_le_sum
  intro a _
  have b := tay (X a) (2*K)
  rw [(even_two_mul K).pow_abs] at b
  exact (mul_le_mul_of_nonneg_left b (wp a)).trans_eq (by ring)

theorem transform_comparison {A B : Type*} [Fintype A] [Fintype B] (tay : ImaginaryTaylor)
    (w X : A→ℝ) (v Y : B→ℝ) (wp : ∀ a,0≤w a) (vp : ∀ b,0≤v b) (K : ℕ) :
    ‖transform w X-transform v Y‖≤
      (∑ j∈range (2*K),‖coeff j‖*|moment w X j-moment v Y j|)+
      (moment w X (2*K)+moment v Y (2*K))/((2*K).factorial:ℝ) := by
  let P := ∑ j∈range (2*K),coeff j*(moment w X j:ℂ)
  let Q := ∑ j∈range (2*K),coeff j*(moment v Y j:ℂ)
  have pd : ‖P-Q‖≤∑ j∈range (2*K),‖coeff j‖*|moment w X j-moment v Y j| := by
    dsimp [P,Q]
    rw [←sum_sub_distrib]
    apply (norm_sum_le ..).trans
    apply sum_le_sum
    intro j _
    rw [←mul_sub,←Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  have f := transform_taylor tay w X wp K
  have g := transform_taylor tay v Y vp K
  have d := dist_triangle (transform w X) P Q
  have e := dist_triangle (transform w X) Q (transform v Y)
  simp only [dist_eq_norm] at d e
  rw [norm_sub_rev Q] at e
  change ‖transform w X-P‖≤_ at f
  change ‖transform v Y-Q‖≤_ at g
  rw [add_div]
  linarith

#print axioms phase_lipschitz
#print axioms transform_comparison
end
end CunninghamChain.OrbitMoments
