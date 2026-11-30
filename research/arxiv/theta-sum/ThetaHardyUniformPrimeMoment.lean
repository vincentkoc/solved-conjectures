import ThetaHardyUniformCutoffMoment
import ThetaSievedWindows

/-! The prime second moment of a full reciprocal hyperbola saves a logarithm up to its quadratic endpoint error. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyUniformPrimeMoment
open ThetaHardyLabelMoment ThetaHardyUniformCutoffMoment ThetaRowCorrelations ThetaHardyHarmonicEndpoint

def lowerRows (N H n : ℕ) := low N (fun d => H/d) (fun d => if d≤H then 1 else 0) n

lemma split (N H n : ℕ) : weighted H H n=lowerRows N H n+tail N H n := by
  classical
  let f (d : ℕ) := (1/(d:ℝ))*row d (H/d) n
  have trunc (A B : ℕ) : ((Icc 2 A).filter fun d => d≤B)=Icc 2 (min A B) := by
    ext d;simp only [mem_filter,mem_Icc,le_min_iff];tauto
  have l : lowerRows N H n=∑ d∈(Icc 2 H).filter (fun d => d≤N),f d := by
    rw [trunc,min_comm,←trunc N H,sum_filter]
    unfold lowerRows low
    apply sum_congr rfl
    intro d _
    dsimp only [f]
    split_ifs <;> simp
  have h : tail N H n=∑ d∈(Icc 2 H).filter (fun d => ¬ d≤N),f d := by
    rw [sum_filter]
    unfold tail low
    apply sum_congr rfl
    intro d _
    dsimp only [f,keep]
    split_ifs <;> first | omega | simp_all
  rw [l,h,sum_filter_add_sum_filter_not]
  rfl

lemma scale {N : ℕ} (hN : 2≤N) : (denominatorWeight N)⁻¹^2*log (N:ℝ)≤8 := by
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have w : 0<denominatorWeight N := rpow_pos_of_pos pos _
  have e : denominatorWeight N^2=(N:ℝ)^(1/8:ℝ) := by
    rw [denominatorWeight,←rpow_mul_natCast pos.le]
    norm_num
  rw [inv_pow,←div_eq_inv_mul,div_le_iff₀ (sq_pos_of_pos w),e]
  linarith only [log_natCast_le_rpow_div N (by norm_num : (0:ℝ)<1/8)]

theorem original : ∃ C : ℝ,0≤C ∧ ∀ N H : ℕ,2≤N → ∀ s : Finset ℕ,
    (∀ p∈s,p.Prime ∧ N<p ∧ p≤N^64) →
    (∑ p∈s,(weighted H H p)^2)≤C*((N:ℝ)^64/log N+H^2) := by
  classical
  obtain ⟨A,a,lowB⟩ := ThetaSievedWindows.low_prime_band
  obtain ⟨B,b,highB⟩ := ThetaHardyUniformCutoffMoment.original
  refine ⟨2*A+32*B+4*majorant^2,by positivity,?_⟩
  intro N H n s primes
  have pos : (0:ℝ)<N := Nat.cast_pos.mpr (by omega)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have low := lowB N n (fun d => H/d) (fun d : ℕ => if d≤H then (1:ℝ) else 0) 1
    (by norm_num) (by intro d _;split_ifs <;> norm_num) s primes
  simp only [one_pow,mul_one] at low
  have incl : s⊆range (N^64+1) := fun p hp => mem_range.mpr (Nat.lt_succ_of_le (primes p hp).2.2)
  have high := (sum_le_sum_of_subset_of_nonneg incl (fun i _ _ => sq_nonneg (tail N H i))).trans (highB N H (N^64+1) (by omega))
  have main : ((N^64+1:ℕ):ℝ)*(denominatorWeight N)⁻¹^2≤16*((N:ℝ)^64/log N) := by
    rw [mul_div_assoc',le_div_iff₀ lp]
    have power : 1≤(N:ℝ)^64 := one_le_pow₀ (by linarith only [show (2:ℝ)≤N by exact_mod_cast n])
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (scale n) (show 0≤(N:ℝ)^64+1 by positivity),power]
  have up := high.trans (add_le_add_left (mul_le_mul_of_nonneg_right main b) _)
  have row (p : ℕ) : (weighted H H p)^2≤2*(lowerRows N H p)^2+2*(tail N H p)^2 := by
    rw [split];nlinarith only [sq_nonneg (lowerRows N H p-tail N H p)]
  apply (sum_le_sum (s:=s) (fun p _ => row p)).trans
  rw [sum_add_distrib,←mul_sum,←mul_sum]
  change (∑ p∈s,(lowerRows N H p)^2)≤_ at low
  rw [mul_div_assoc] at low
  let L := (N:ℝ)^64/log N
  change (∑ p∈s,(lowerRows N H p)^2)≤A*L at low
  change (∑ p∈s,(tail N H p)^2)≤16*L*B+2*((H:ℝ)*majorant)^2 at up
  change _≤(2*A+32*B+4*majorant^2)*(L+(H:ℝ)^2)
  have Ln : 0≤L := div_nonneg (by positivity) lp.le
  nlinarith only [low,up,mul_nonneg a (sq_nonneg (H:ℝ)),mul_nonneg b (sq_nonneg (H:ℝ)),
    mul_nonneg (sq_nonneg majorant) Ln]

end Arxiv.«2501.03234».ThetaHardyUniformPrimeMoment
#print axioms Arxiv.«2501.03234».ThetaHardyUniformPrimeMoment.original
