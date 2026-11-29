import ThetaPeriodMeans

/-! Pairwise periods give an endpoint cost with a separate envelope for each row. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyPeriodEndpoint
open ThetaPeriodMeans

theorem square {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℕ → ℝ)
    (B : ι → ℝ) {P : ℕ} (hP : 0<P) (hd : ∀ i∈s,0<d i)
    (hdiv : ∀ i∈s,∀ j∈s,d i*d j∣P) (hf : ∀ i∈s,OnMod (d i) (f i))
    (hb : ∀ i∈s,∀ n,|f i n|≤B i) (X : ℕ) :
    (∑ n∈range X,(∑ i∈s,f i n)^2) ≤ (X:ℝ)*mean P (fun n => (∑ i∈s,f i n)^2)
      + 2*(∑ i∈s,(d i:ℝ)*B i)^2 := by
  classical
  have entry (i) (hi : i∈s) (j) (hj : j∈s) : ∑ n∈range X,f i n*f j n ≤
      (X:ℝ)*mean P (fun n => f i n*f j n)+2*((d i:ℝ)*B i)*((d j:ℝ)*B j) := by
    have hmod : OnMod (d i*d j) (fun n => f i n*f j n) := fun n =>
      congrArg₂ (·*·) (onMod_lift (Nat.dvd_mul_right (d i) (d j)) (hf i hi) n)
        (onMod_lift (Nat.dvd_mul_left (d j) (d i)) (hf j hj) n)
    have hsup (n) : |f i n*f j n|≤B i*B j := by
      rw [abs_mul]
      exact mul_le_mul (hb i hi n) (hb j hj n) (abs_nonneg _) ((abs_nonneg _).trans (hb i hi n))
    have E := (le_abs_self _).trans (finite_period_error (Nat.mul_pos (hd i hi) (hd j hj))
      hP (hdiv i hi j hj) hmod hsup X)
    push_cast at E
    linarith only [E]
  have expand (Q : ℕ) : ∑ n∈range Q,(∑ i∈s,f i n)^2 =
      ∑ i∈s,∑ j∈s,∑ n∈range Q,f i n*f j n := by
    simp_rw [pow_two,sum_mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
  rw [expand,mean,expand]
  apply (sum_le_sum (s:=s) (fun i hi => sum_le_sum (s:=s) (fun j hj => entry i hi j hj))).trans_eq
  simp only [sum_add_distrib,mean,← mul_sum,← sum_div,← sum_mul,pow_two]
  ring

end Arxiv.«2501.03234».ThetaHardyPeriodEndpoint
#print axioms Arxiv.«2501.03234».ThetaHardyPeriodEndpoint.square
