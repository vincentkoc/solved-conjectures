import ThetaDiagonalBernoulliApproximation
import ThetaDiagonalRationalCoefficients

/-! Rational endpoints for the Bernoulli polynomial of the third diagonal constant. -/
namespace Arxiv.«2501.03234».ThetaDiagonalRationalEnclosure
open Real Finset ThetaDiagonalBernoulliApproximation ThetaDiagonalRationalCoefficients
open ThetaDiagonalBernoulliValues ThetaDiagonalThirdTerm
noncomputable section

def positive (N : ℕ) (x : ℝ) := ∑ r∈range N,(main r:ℝ)*x^(4*r+2)
def negative (N : ℕ) (x : ℝ) :=
  ∑ r∈range N,∑ s∈range N,(cross r s:ℝ)*x^(4*r+2*s+4)

theorem identity (N : ℕ) : value N=positive N π-negative N π := by
  have hW (r : ℕ) : weight r=(outer r:ℝ)*π^(2*r+1) := by
    dsimp [weight,outer];rw [ratio_eq];push_cast
    rw [show 2*r+2=(2*r+1)+1 by omega,pow_succ];field_simp
  have hO (r : ℕ) : oddValue r=(odd r:ℝ)*π^(2*r+2) := by
    dsimp [oddValue,odd];rw [ratio_eq];push_cast;ring
  unfold value positive negative
  rw [←sum_sub_distrib];apply sum_congr rfl;intro r _
  rw [mul_sub,mul_sum];congr 1
  · dsimp [main];push_cast
    rw [hW,hO,show 4*r+2=(2*r+1)+(2*r+1) by omega,pow_add,
      show 2*r+2=(2*r+1)+1 by omega,pow_succ];field_simp;ring
  · apply sum_congr rfl;intro s _
    dsimp [cross];push_cast
    rw [hW,hO,hW,show 4*r+2*s+4=((2*r+1)+(2*r+2))+(2*s+1) by omega,pow_add,pow_add]
    ring

def posQ (N : ℕ) (x : ℚ) := ∑ r∈range N,main r*x^(4*r+2)
def negQ (N : ℕ) (x : ℚ) := ∑ r∈range N,∑ s∈range N,cross r s*x^(4*r+2*s+4)

theorem endpoints (N : ℕ) {l h : ℚ} (hl : 0≤l) (hlπ : (l:ℝ)≤π) (hπh : π≤(h:ℝ)) :
    ((posQ N l-negQ N h-(1/2:ℚ)*(1/4)^N:ℚ):ℝ)≤ -nextConstant ∧
    -nextConstant≤((posQ N h-negQ N l+(1/2:ℚ)*(1/4)^N:ℚ):ℝ) := by
  have hp {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : positive N x≤positive N y := by
    exact sum_le_sum (fun r _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (main_nonneg r))
  have hn {x y : ℝ} (hx : 0≤x) (hxy : x≤y) : negative N x≤negative N y := by
    exact sum_le_sum (fun r _ => sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy _) (cross_nonneg r s)))
  have h₁ := sub_le_sub (hp (by exact_mod_cast hl) hlπ) (hn pi_pos.le hπh)
  have h₂ := sub_le_sub (hp pi_pos.le hπh) (hn (by exact_mod_cast hl) hlπ)
  have hE := abs_le.mp (ThetaDiagonalBernoulliApproximation.error N)
  rw [identity] at hE
  have hP (q : ℚ) : (posQ N q:ℝ)=positive N q := by push_cast [posQ];rfl
  have hM (q : ℚ) : (negQ N q:ℝ)=negative N q := by push_cast [negQ];rfl
  push_cast;rw [hP,hP,hM,hM]
  constructor <;> linarith only [h₁,h₂,hE.1,hE.2]

#print axioms identity
#print axioms endpoints
end
end Arxiv.«2501.03234».ThetaDiagonalRationalEnclosure
