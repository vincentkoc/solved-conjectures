import ThetaHardyUniformPrimeShell
import ThetaHardyUniformPrimeMoment

/-! The aggregate energy of every dyadic cutoff mesh fits the unweighted shell budget. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyUniformMeshEnergy
open ThetaHardyUniformPrimeShell ThetaHardyLabelMoment

def node (j q p : ℕ) := weighted (q*2^j) (q*2^j) p
def energy (k K : ℕ) := ∑ j∈range (k+1),∑ q∈range (K+1),∑ p∈sample k,(node j q p)^2

lemma geometric (k : ℕ) : (∑ j∈range (k+1),(4:ℝ)^j)≤2*(4:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [sum_range_succ,pow_succ]
    linarith only [ih,pow_nonneg (by norm_num : (0:ℝ)≤4) k]

theorem original (K : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ k : ℕ,1<k → energy k K≤C*(4:ℝ)^k := by
  obtain ⟨B,b,est⟩ := ThetaHardyUniformPrimeMoment.original
  let D := (32/log (2:ℝ))*2^64
  have d : 0≤D := mul_nonneg (div_nonneg (by norm_num) (log_pos (by norm_num : (1:ℝ)<2)).le) (by norm_num)
  refine ⟨((K:ℝ)+1)*B*(D+2*K^2),by positivity,?_⟩
  intro k h
  let N := sieve k
  let V := (N:ℝ)^64/log N
  have cell (j q : ℕ) (m : q∈range (K+1)) : (∑ p∈sample k,(node j q p)^2)≤B*(V+(K:ℝ)^2*(4:ℝ)^j) := by
    have E := est N (q*2^j) (bound k).1 (sample k) (fun _ hx => valid h hx)
    have qk : q≤K := Nat.lt_succ_iff.mp (mem_range.mp m)
    have sq : ((q*2^j:ℕ):ℝ)^2≤(K:ℝ)^2*(4:ℝ)^j := by
      push_cast
      rw [mul_pow,←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm j 2]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.pow_le_pow_left qk 2) (by positivity)
    exact E.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl sq) b)
  have slice (j : ℕ) : (∑ q∈range (K+1),∑ p∈sample k,(node j q p)^2)≤
      ((K:ℝ)+1)*B*(V+(K:ℝ)^2*4^j) := by
    have E := sum_le_sum (s:=range (K+1)) (cell j)
    simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc] using E
  apply (sum_le_sum (s:=range (k+1)) (fun j _ => slice j)).trans
  rw [←mul_sum,sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,mul_assoc]
  simp only [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0≤(K:ℝ)+1)
  apply mul_le_mul_of_nonneg_left _ b
  have main : ((k:ℝ)+1)*V≤D*(4:ℝ)^k := by simpa only [V,D,N,mul_div_assoc] using budget k
  nlinarith only [main,mul_le_mul_of_nonneg_left (geometric k) (sq_nonneg (K:ℝ))]

end Arxiv.«2501.03234».ThetaHardyUniformMeshEnergy
#print axioms Arxiv.«2501.03234».ThetaHardyUniformMeshEnergy.original
