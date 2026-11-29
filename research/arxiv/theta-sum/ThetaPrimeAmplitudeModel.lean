import ThetaConductorPolynomials
import ThetaUniformEulerCutoff
import ThetaLValueSquareApproximation

/-! Polynomial models of the weighted squared L-value in the theta coefficient formula. -/
namespace Arxiv.«2501.03234».ThetaPrimeAmplitudeModel
open Finset Complex DirichletCharacter ThetaConductorPolynomials ThetaConductorHarmonicTail
open ThetaDirichletEuler
open scoped ComplexConjugate
noncomputable section

def c (z : ℂ) : Poly := algebraMap ℂ Poly z
def F (l : ℕ) : Poly := if l=2 then 0 else
  (1-bar l)*(1-var l*c (l:ℂ)⁻¹)*c (((l:ℝ)/(l-1):ℝ):ℂ)
def W (T : ℕ) : Poly := ∑ n∈range T,(∏ l∈n.primeFactors,F l)*c ((n:ℂ)^2)⁻¹
def P (M : ℕ) : Poly := ∑ n∈range M,var n*c (n:ℂ)⁻¹
def model (M T : ℕ) : Poly := (2-var 2)^2*W T*(P M)^2

variable {p : ℕ} [Fact p.Prime]
def target (χ : DirichletCharacter ℂ p) : ℂ := (2-χ 2)^2*(∑' n,weight χ n)*LFunction χ 1^2

@[simp] theorem eval_c (χ : DirichletCharacter ℂ p) (z : ℂ) : eval χ (c z)=z := (eval χ).commutes z

theorem F_eq (χ : DirichletCharacter ℂ p) {l : ℕ} (hl : l<p) (hpr : l.Prime) :
    eval χ (F l)=factor χ l := by
  by_cases h : l=2
  · simp [F,factor,h]
  · have nd : ¬l∣p := fun hd => ((Nat.dvd_prime Fact.out).mp hd).elim hpr.ne_one hl.ne
    simp [F,factor,h,nd,var_eq,bar_eq,ThetaDirichletRows.symbol,←MulChar.star_apply',div_eq_mul_inv]

theorem W_eq (χ : DirichletCharacter ℂ p) {T : ℕ} (hT : T≤p) :
    eval χ (W T)=∑ n∈range T,weight χ n := by
  simp only [W,map_sum,map_mul,map_prod,eval_c,weight,div_eq_mul_inv]
  apply sum_congr rfl;intro n hn
  congr 1
  exact prod_congr rfl (fun l hl => F_eq χ ((Nat.le_of_mem_primeFactors hl).trans_lt ((mem_range.mp hn).trans_le hT))
    (Nat.prime_of_mem_primeFactors hl))

theorem model_eq (χ : DirichletCharacter ℂ p) {M T : ℕ} (hT : T≤p) :
    eval χ (model M T)=(2-χ 2)^2*(∑ n∈range T,weight χ n)*shortSum M χ^2 := by
  simp [model,P,W_eq χ hT,shortSum,var_eq,div_eq_mul_inv,map_ofNat]

theorem short_bound (χ : DirichletCharacter ℂ p) (M : ℕ) : ‖shortSum M χ‖ ≤ M := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _n∈range M,(1:ℝ) := by
      apply sum_le_sum;intro n _
      rw [norm_div,Complex.norm_natCast]
      rcases n with _|n
      · simp
      · apply (div_le_one (by positivity)).mpr
        exact (χ.norm_le_one _).trans (by exact_mod_cast Nat.succ_pos n)
    _ = _ := by simp

theorem two_bound (χ : DirichletCharacter ℂ p) : ‖(2:ℂ)-χ 2‖ ≤ 3 := by
  apply (norm_sub_le ..).trans
  rw [Complex.norm_ofNat]
  linarith only [χ.norm_le_one (2:ZMod p)]

theorem diff (χ : DirichletCharacter ℂ p) {M T : ℕ} (hT : T≤p) :
    ‖target χ-eval χ (model M T)‖^2 ≤
      2592*‖LFunction χ 1^2-shortSum M χ^2‖^2+
      162*(M:ℝ)^4*‖(∑' n,weight χ n)-∑ n∈range T,weight χ n‖^2 := by
  let A := (2-χ 2)^2
  let V := ∑' n,weight χ n
  let U := ∑ n∈range T,weight χ n
  let L := LFunction χ 1^2
  let B := shortSum M χ^2
  have e : target χ-eval χ (model M T)=A*V*(L-B)+A*(V-U)*B := by
    rw [model_eq χ hT];unfold target;dsimp only [A,V,U,L,B];ring
  have a : ‖A‖ ≤ 9 := by rw [show A=(2-χ 2)^2 from rfl,norm_pow];simpa only [show (3:ℝ)^2=9 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) (two_bound χ) 2
  have b : ‖B‖ ≤ (M:ℝ)^2 := by rw [show B=shortSum M χ^2 from rfl,norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (short_bound χ M) _
  have v := ThetaConductorDecay.product_upper χ
  have hu : ‖target χ-eval χ (model M T)‖ ≤ 36*‖L-B‖+9*‖V-U‖*(M:ℝ)^2 := by
    rw [e];apply (norm_add_le ..).trans;simp only [norm_mul];apply add_le_add
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      simpa only [show (9:ℝ)*4=36 by norm_num] using mul_le_mul a v (norm_nonneg _) (by norm_num)
    · gcongr
  have H := pow_le_pow_left₀ (norm_nonneg _) hu 2
  change _ ≤ 2592*‖L-B‖^2+162*(M:ℝ)^4*‖V-U‖^2
  nlinarith only [H,sq_nonneg (36*‖L-B‖-9*‖V-U‖*(M:ℝ)^2)]

#print axioms model_eq
#print axioms diff
end
end Arxiv.«2501.03234».ThetaPrimeAmplitudeModel
