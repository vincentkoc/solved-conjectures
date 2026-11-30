import ThetaHardyRelativeMeshEnergy
import ThetaHardyPrimeDensityFilter

/-! Prime normalization for a cumulative dyadic shell, including the primes below the sieve level. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeNormalization
open ThetaHardyRelativeMeshEnergy (factor)
open ThetaHardyRelativeMeshWeights (endpoint weight)
open ThetaHardyUniformPrimeShell (sieve)

def count (k : ℕ) : ℝ := Nat.primeCounting (4^k)

lemma prime_lower : ∀ᶠ k : ℕ in atTop,(4:ℝ)^k≤(4*count k)*((k:ℝ)+1) := by
  have T : Tendsto (fun k : ℕ => 4^k) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [T.eventually ThetaPrimeDensity.prime_count_lower] with k h
  have l : 0<log (2:ℝ) := log_pos (by norm_num)
  have eq : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num
  change log 2/2*((4^k:ℕ):ℝ)≤count k*log ((4^k:ℕ):ℝ) at h
  push_cast at h
  rw [log_pow,eq] at h
  have b := (le_of_mul_le_mul_right (a:=log 2) (show (4:ℝ)^k*log 2≤4*count k*k*log 2 by linarith only [h]) l)
  linarith only [b,show 0≤count k by unfold count;positivity]

lemma square_le {k : ℕ} (h : 6≤k) : (k+1)^2≤2^k := by
  induction k,h using Nat.le_induction with
  | base => decide
  | succ k h ih =>
    rw [pow_succ (2:ℕ)]
    nlinarith only [ih,h,Nat.mul_le_mul (by omega : 3≤k) (le_refl k)]

lemma small {k : ℕ} (h : 6≤k) : (sieve k:ℝ)≤endpoint k := by
  have s : sieve k≤2^k := Nat.pow_le_pow_right (by decide) (show k/32+1≤k by omega)
  have hc := Nat.mul_le_mul s (square_le h)
  rw [←mul_pow] at hc
  unfold endpoint weight
  rw [one_div,←div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact_mod_cast hc

theorem original : ∃ D : ℝ,0<D ∧ ∀ᶠ k : ℕ in atTop,
    0<count k ∧ factor k≤D*count k ∧ endpoint k≤4*count k/((k:ℝ)+1) ∧
    (sieve k:ℝ)≤4*count k/((k:ℝ)+1) := by
  let A := (32/log (2:ℝ))*2^64
  have a : 0<A := by dsimp [A];positivity
  refine ⟨4*A,by positivity,?_⟩
  filter_upwards [prime_lower,eventually_ge_atTop 6] with k h large
  have c : 0<count k := by by_contra! nope; nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg (by linarith : 4*count k≤0) (show 0≤(k:ℝ)+1 by positivity),pow_pos (by norm_num : (0:ℝ)<4) k]
  have z : 0<(k:ℝ)+1 := by positivity
  have f : ((k:ℝ)+1)*factor k≤A*4^k := by simpa only [factor,A,mul_div_assoc] using ThetaHardyUniformPrimeShell.budget k
  have m : endpoint k≤4*count k/((k:ℝ)+1) := by
    unfold endpoint weight
    rw [one_div,←div_eq_inv_mul,div_le_div_iff₀ (sq_pos_of_pos z) z]
    nlinarith only [mul_le_mul_of_nonneg_right h z.le]
  refine ⟨c,?_,m,(small large).trans m⟩
  apply le_of_mul_le_mul_left (a:=(k:ℝ)+1) _ z
  nlinarith only [f,mul_le_mul_of_nonneg_left h a.le]

end Arxiv.«2501.03234».ThetaHardyRelativeNormalization
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeNormalization.original
