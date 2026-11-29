import HosoyaPolynomialMissingFraction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Compare the empirical characteristic functions using the uniform mean
of the removed factors. The averaging convention here is 1 ≤ n ≤ N. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial Filter Topology
noncomputable section

def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)
def characteristicCount (v : ℕ→ℕ) (N : ℕ) (t a s : ℝ) : ℂ :=
  (1/(N:ℂ))*∑ n∈Icc 1 N,phase (t*((v n-a)/s))

private theorem phase_distance (a b : ℝ) : ‖phase a-phase b‖≤|a-b| := by
  have e : phase a-phase b = phase b*(phase (a-b)-1) := by
    dsimp [phase]
    rw [mul_sub,←Complex.exp_add,mul_one]
    have arg : Complex.I*(b:ℂ) + Complex.I*((a-b:ℝ):ℂ) = Complex.I*(a:ℂ) := by push_cast; ring
    rw [arg]
  rw [e,norm_mul,show ‖phase b‖=1 from Complex.norm_exp_I_mul_ofReal b,one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

theorem characteristic_compare (f : ℤ[X]) (fn : f≠0) (d : ℕ) (dp : 0<d) :
    ∃ C : ℝ, 0≤C ∧ ∀ r N : ℕ, 1≤N → ∀ t a s : ℝ, 0<s →
      ‖characteristicCount (missingCount f r d) N t a s -
        characteristicCount (factorCount f) N t a s‖ ≤ C*|t|/s := by
  classical
  obtain ⟨C,cn,mean⟩ := shared_prime_mean_bound f fn d dp
  refine ⟨2*C,by positivity,?_⟩
  intro r N np t a s sp
  let V := missingCount f r d
  let T := factorCount f
  let J (n : ℕ) : ℝ := (sharedPrimes f r d n).card
  have small (n : ℕ) :
      ‖phase (t*((V n-a)/s))-phase (t*((T n-a)/s))‖ ≤ (|t|/s)*J n := by
    have parts : (V n:ℝ)+J n=T n := by dsimp [V,T,J]; exact_mod_cast partition_count f r d n
    apply (phase_distance ..).trans
    rw [←parts,show t*((↑(V n)-a)/s)-t*((↑(V n)+J n-a)/s)=-(t/s)*J n by ring,
      abs_mul,abs_neg,abs_div,abs_of_pos sp,abs_of_nonneg (by dsimp [J];positivity : 0≤J n)]
  have bound : ∑ n∈Icc 1 N,J n ≤ C*(N+1) := by
    have inc : Icc 1 N⊆range (N+1) := fun _ hn => mem_range.mpr (Nat.lt_succ_of_le (mem_Icc.mp hn).2)
    apply (sum_le_sum_of_subset_of_nonneg inc (fun n _ _ => by dsimp [J];positivity)).trans
    simpa [J] using mean r (N+1) (by omega)
  have nr : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  dsimp only [characteristicCount]
  rw [←mul_sub,←sum_sub_distrib,norm_mul,norm_div,norm_one,Complex.norm_natCast]
  calc
    _ ≤ (1/(N:ℝ))*∑ n∈Icc 1 N,‖phase (t*((V n-a)/s))-phase (t*((T n-a)/s))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le ..) (by positivity)
    _ ≤ (1/(N:ℝ))*∑ n∈Icc 1 N,(|t|/s)*J n :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => small n) (by positivity)
    _ ≤ (1/(N:ℝ))*((|t|/s)*(C*(N+1))) := by
      rw [←mul_sum]
      gcongr
    _ ≤ (1/(N:ℝ))*((|t|/s)*(C*(2*N))) := by
      have ne : (N:ℝ)+1≤2*N := by exact_mod_cast (by omega : N+1≤2*N)
      gcongr
    _ = _ := by field_simp

#print axioms characteristic_compare
end
end Arxiv.«2211.10788».PolynomialEscape
