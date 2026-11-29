import ThetaHardyLabelMoment

/-! Abel summation by the product of the primitive label coordinates. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyLabelAbel
open ThetaRowCorrelations ThetaHardyLabelMoment

def raw (d H n : ℕ) : ℝ := ∑ u∈range (H/d),(wave n d (u+1):ℝ)
def mass (d H n : ℕ) := (1/(d:ℝ))*row d (H/d) n

lemma jump {d : ℕ} (hd : 0<d) (H n : ℕ) :
    raw d (H+1) n-raw d H n=(H+1:ℕ)*(mass d (H+1) n-mass d H n) := by
  unfold raw mass row
  by_cases h : d∣H+1
  · have q := Nat.succ_div_of_dvd h
    have prod : d*(H/d+1)=H+1 := by rw [← q,Nat.mul_div_cancel' h]
    have realprod : (d:ℝ)*((H/d:ℕ)+1:ℝ)=(H:ℝ)+1 := by exact_mod_cast prod
    rw [q,sum_range_succ,sum_range_succ]
    push_cast
    have nz : ((H/d:ℕ)+1:ℝ)≠0 := by positivity
    have dn : (d:ℝ)≠0 := by positivity
    rw [← realprod]
    field_simp
    <;> ring
  · rw [Nat.succ_div_of_not_dvd h]
    ring

theorem abel (Q H n : ℕ) :
    unweighted Q H n=(H:ℝ)*weighted Q H n-∑ k∈range H,weighted Q k n := by
  induction H with
  | zero => simp [unweighted,weighted,low,row]
  | succ H ih =>
    have step : unweighted Q (H+1) n-unweighted Q H n=
        (H+1:ℕ)*(weighted Q (H+1) n-weighted Q H n) := by
      change (∑ d∈Icc 2 Q,raw d (H+1) n)-(∑ d∈Icc 2 Q,raw d H n)=
        (H+1:ℕ)*((∑ d∈Icc 2 Q,mass d (H+1) n)-(∑ d∈Icc 2 Q,mass d H n))
      rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
      apply sum_congr rfl
      intro d hd
      exact jump (by have := (mem_Icc.mp hd).1; omega) H n
    rw [sum_range_succ]
    push_cast at step ⊢
    linarith only [step,ih]

end Arxiv.«2501.03234».ThetaHardyLabelAbel
#print axioms Arxiv.«2501.03234».ThetaHardyLabelAbel.abel
