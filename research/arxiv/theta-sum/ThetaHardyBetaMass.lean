import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Euler's beta integral for the exact finite product controlling the Hardy cutoff weights. -/
noncomputable section
open MeasureTheory Set Finset Real
namespace Arxiv.«2501.03234».ThetaHardyBetaMass

def mass (k : ℕ) (a : ℝ) := (k.factorial:ℝ)/(∏ j∈range k,(a+1+j))
def density (j : ℕ) (u : ℝ) := ((j:ℝ)+1)*(1-u)^j
def integrand (j : ℕ) (a u : ℝ) := density j u*u^a

lemma density_cont (j : ℕ) : Continuous (density j) := by unfold density;fun_prop
lemma continuous_kernel (j : ℕ) {a : ℝ} (ha : 0<a) : Continuous (integrand j a) :=
  (density_cont j).mul (Real.continuous_rpow_const ha.le)
lemma nn (j : ℕ) (a : ℝ) {u : ℝ} (hu : u∈Icc (0:ℝ) 1) : 0≤ integrand j a u :=
  mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr hu.2) _)) (rpow_nonneg hu.1 _)

lemma total_density (j : ℕ) (a b : ℝ) : (∫ u in a..b,density j u)=(1-a)^(j+1)-(1-b)^(j+1) := by
  rw [show (∫ u in a..b,density j u)=((j:ℝ)+1)*∫ u in a..b,(1-u)^j from intervalIntegral.integral_const_mul ..,
    intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^j),integral_pow]
  field_simp

lemma beta {a : ℝ} (ha : 0<a) (j : ℕ) : (∫ u in (0:ℝ)..1,u^a*(1-u)^j)=
    (j.factorial:ℝ)/(∏ i∈range (j+1),(a+1+i)) := by
  have H := Complex.betaIntegral_eval_nat_add_one_right (u:=((a+1:ℝ):ℂ)) (by simpa using (by linarith : 0<a+1)) j
  apply Complex.ofReal_injective
  rw [←intervalIntegral.integral_ofReal]
  calc _ = Complex.betaIntegral ((a+1:ℝ):ℂ) ((j:ℂ)+1) := by
         unfold Complex.betaIntegral
         apply intervalIntegral.integral_congr
         intro u hu
         rw [Set.uIcc_of_le zero_le_one] at hu
         change (↑(u^a*(1-u)^j):ℂ)=(u:ℂ)^((↑(a+1:ℝ):ℂ)-1)*(1-(u:ℂ))^((j:ℂ)+1-1)
         simp only [Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_one,
           Complex.ofReal_add,add_sub_cancel_right,Complex.cpow_natCast,Complex.ofReal_cpow hu.1]
       _ = _ := by rw [H];push_cast <;> rfl

theorem evaluate {a : ℝ} (ha : 0<a) (j : ℕ) : (∫ u in (0:ℝ)..1,integrand j a u)=mass (j+1) a := by
  have eq : integrand j a=(fun u => ((j:ℝ)+1)*(u^a*(1-u)^j)) := by funext u;unfold integrand density;ring
  rw [eq,intervalIntegral.integral_const_mul,beta ha,mass,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  ring

lemma product (k : ℕ) (a : ℝ) : mass k a=∏ j∈range k,(((j:ℝ)+1)/(a+1+j)) := by
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    rw [prod_range_succ,←ih,mass,mass,Nat.factorial_succ,Nat.cast_mul,prod_range_succ,Nat.cast_succ]
    rw [div_mul_div_comm]
    ring

#print axioms total_density
#print axioms evaluate
#print axioms product
end Arxiv.«2501.03234».ThetaHardyBetaMass
