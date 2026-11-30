import ThetaHardyRelativeMeshWeights

/-! Prime energy at all sufficiently large dyadic product scales in the full initial segment. -/
noncomputable section
open Real Finset
namespace Arxiv.«2501.03234».ThetaHardyRelativeMeshEnergy
open ThetaHardyUniformPrimeShell (sieve)
open ThetaHardyUniformMeshEnergy (node)
open ThetaHardyRelativeMeshWeights

def sample (k : ℕ) := (Nat.primesLE (4^(k+1))).filter fun p => sieve k<p
def factor (k : ℕ) := (sieve k:ℝ)^64/log (sieve k:ℝ)
def energy (k J K : ℕ) :=
  ∑ j∈Ico J (k+1), weight j*(∑ q∈range (K+1),∑ p∈sample k,(node j q p)^2)

lemma scale (K : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ k j : ℕ,
    (∑ q∈range (K+1),∑ p∈sample k,(node j q p)^2)≤C*(factor k+(4:ℝ)^j) := by
  obtain ⟨B,b,est⟩ := ThetaHardyUniformPrimeMoment.original
  let C := ((K:ℝ)+1)*B*(1+K^2)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro k j
  have v : 0≤factor k := div_nonneg (by positivity) (log_nonneg (show (1:ℝ)≤ sieve k by exact_mod_cast (show 1≤ sieve k from (by have := (ThetaHardyUniformPrimeShell.bound k).1;omega))))
  have cell (q : ℕ) (m : q∈range (K+1)) : (∑ p∈sample k,(node j q p)^2)≤B*(factor k+(K:ℝ)^2*4^j) := by
    have E := est (sieve k) (q*2^j) (ThetaHardyUniformPrimeShell.bound k).1 (sample k)
      (by intro p mem;obtain ⟨pr,lo⟩ := mem_filter.mp mem;obtain ⟨le,hp⟩ := Nat.mem_primesLE.mp pr
          exact ⟨hp,lo,le.trans (ThetaHardyUniformPrimeShell.bound k).2.1⟩)
    have h : (q:ℝ)≤K := by exact_mod_cast (Nat.lt_succ_iff.mp (mem_range.mp m))
    have sq : ((q*2^j:ℕ):ℝ)^2≤(K:ℝ)^2*(4:ℝ)^j := by
      push_cast
      rw [mul_pow,←pow_mul,show (4:ℝ)=2^2 by norm_num,←pow_mul,Nat.mul_comm j 2]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (by positivity)
    exact E.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl sq) b)
  have A := sum_le_sum (s:=range (K+1)) cell
  simp only [sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at A
  apply A.trans
  dsimp [C]
  rw [←mul_assoc,mul_assoc (((K:ℝ)+1)*B)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg (sq_nonneg (K:ℝ)) v,pow_nonneg (by norm_num : (0:ℝ)≤4) j]

theorem original (K : ℕ) : ∃ C : ℝ,0≤C ∧ ∀ k J : ℕ,2≤k → 0<J →
    energy k J K≤C*(factor k/(J:ℝ)+4*endpoint k) := by
  obtain ⟨C,c,main⟩ := scale K
  refine ⟨C,c,?_⟩
  intro k J h pos
  have v : 0≤factor k := div_nonneg (by positivity) (log_nonneg (by exact_mod_cast
    (show 1≤ sieve k by have := (ThetaHardyUniformPrimeShell.bound k).1;omega)))
  have cost := sum_le_sum (s:=Ico J (k+1)) (fun j _ => mul_le_mul_of_nonneg_left (main k j) (nonneg j))
  change energy k J K≤_ at cost
  apply cost.trans
  simp_rw [show ∀ j : ℕ,weight j*(C*(factor k+4^j))=C*(weight j*factor k+endpoint j) by
    intro j;unfold endpoint;ring]
  rw [←mul_sum,sum_add_distrib,←sum_mul]
  apply mul_le_mul_of_nonneg_left _ c
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (tail J k pos) v).trans_eq (by ring)
  · exact (sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      (fun j _ _ => endpoint_nonneg j)).trans (envelope k h)

end Arxiv.«2501.03234».ThetaHardyRelativeMeshEnergy
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMeshEnergy.original
