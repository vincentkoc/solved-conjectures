import ThetaHardyCarryBands

/-! Summing affine parity tests across the carry bands gives a uniform conditional correlation. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyCarryAverage
open ThetaHardyAffineParity ThetaHardyParityDiscrepancy ThetaHardyCarryBands

def profile {c : ℕ} (p u : ℕ) (a : ℕ → ZMod c) (v : (ZMod c)ˣ) (t : ℕ) : ℝ :=
  parity (u*t/p)*wave (a (u*t/p)) v t

lemma strip {c u p : ℕ} (hp : 0<p) (hu : 0<u) (hc : c%2=1) (m : ℕ) (a : ℕ → ZMod c) (v : (ZMod c)ˣ) :
    |(∑ j ∈ range (length p u m),profile p u a v (start p u m+j))-
      (parity m:ℝ)*((p:ℝ)/u/c)| ≤ 2*c+1 := by
  have cp : (1:ℝ)≤c := by exact_mod_cast (show 1≤c by omega)
  have e : (∑ j ∈ range (length p u m),profile p u a v (start p u m+j))=
    (parity m : ℝ)*total (a m) v (start p u m) (length p u m) := by
    unfold total
    push_cast
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    simp only [profile,quotient hp hu (mem_range.mp hj)]
  rw [e,←mul_sub,abs_mul]
  have hpar : |(parity m:ℝ)|=1 := by simp [parity,abs_pow]
  rw [hpar,one_mul]
  have H := interval hc (a m) v (start p u m) (length p u m)
  have Q := rounding hu p m
  have hdiv : |((length p u m:ℝ)-(p:ℝ)/u)/c|≤1 := by
    rw [abs_div,abs_of_nonneg (by linarith : (0:ℝ)≤c)]
    exact (div_le_one (by linarith)).mpr (Q.trans cp)
  rw [sub_div] at hdiv
  exact (abs_sub_le _ ((length p u m:ℝ)/c) _).trans (add_le_add H hdiv)

lemma partial_sum {c u p : ℕ} (hp : 0<p) (hu : 0<u) (hc : c%2=1) (k : ℕ) (a : ℕ → ZMod c) (v : (ZMod c)ˣ) :
    |(∑ t ∈ range (start p u k),profile p u a v t)-
      (∑ m ∈ range k,(parity m:ℝ))*((p:ℝ)/u/c)| ≤ k*(2*c+1) := by
  induction k with
  | zero => simp [(endpoints hu p).1]
  | succ k ih =>
    have h : start p u (k+1)=start p u k+length p u k := by
      unfold length
      have := step hu p k
      omega
    rw [h,sum_range_add,sum_range_succ,add_mul,Nat.cast_succ,add_mul,one_mul]
    rw [show ∀ x y z w : ℝ,x+y-(z+w)=(x-z)+(y-w) by intros;ring]
    exact (abs_add_le ..).trans (add_le_add ih (strip hp hu hc k a v))

theorem correlation {c u p : ℕ} (hp : 0<p) (hu : u%2=1) (hc : c%2=1) (a : ℕ → ZMod c) (v : (ZMod c)ˣ) :
    |(∑ t ∈ range p,profile p u a v t)-(p:ℝ)/u/c| ≤ u*(2*c+1) := by
  have up : 0<u := by omega
  have H := partial_sum hp up hc u a v
  have er : (∑ i ∈ range u,(parity i:ℝ))=1 := by exact_mod_cast range_parity hu
  rwa [(endpoints up p).2,er,one_mul] at H

#print axioms correlation
end Arxiv.«2501.03234».ThetaHardyCarryAverage
