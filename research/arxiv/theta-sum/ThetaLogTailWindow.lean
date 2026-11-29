import ThetaCesaroReciprocalTail

/-! Inequalities for removing a logarithmic weight on a positive summable tail. -/
namespace Arxiv.«2501.03234».ThetaLogTailWindow
open Finset Filter Real Topology
noncomputable section

def cut (f : ℕ → ℝ) (Y n : ℕ) : ℝ := if Y≤n then f n else 0
def total (f : ℕ → ℝ) (Y : ℕ) : ℝ := ∑' n,cut f Y n

theorem summable {f : ℕ → ℝ} (hf : Summable f) (Y : ℕ) : Summable (cut f Y) :=
  by
    apply (hf.indicator (Set.Ici Y)).congr
    intro n;by_cases h : Y≤n <;> simp [Set.indicator,cut,h]

theorem shifted {f : ℕ → ℝ} (hf : Summable f) (Y : ℕ) : total f Y=∑' i : ℕ,f (Y+i) := by
  have H := (summable hf Y).sum_add_tsum_nat_add Y
  have z : ∑ n∈range Y,cut f Y n=0 := sum_eq_zero (fun n hn => if_neg (Nat.not_le.mpr (mem_range.mp hn)))
  rw [z,zero_add] at H
  rw [total,←H]
  exact tsum_congr (fun i => by rw [cut,if_pos (Nat.le_add_left ..),Nat.add_comm])

theorem nonneg {f : ℕ → ℝ} (hf : ∀ n,0 ≤ f n) (Y : ℕ) : 0 ≤ total f Y :=
  tsum_nonneg (fun n => by unfold cut;split <;> simp [hf])

theorem windows {u : ℕ → ℝ} (hu : ∀ n,0 ≤ u n) (hs : Summable u)
    (hv : Summable (fun n : ℕ => log n*u n)) {A Y : ℕ} (hA : 0<A) (hY : 0<Y) :
    log Y*total u Y ≤ total (fun n : ℕ => log n*u n) Y ∧
    total (fun n : ℕ => log n*u n) Y ≤ log (A*Y:ℕ)*total u Y+total (fun n : ℕ => log n*u n) (A*Y) := by
  let v := fun n : ℕ => log n*u n
  have hAY : Y ≤ A*Y := Nat.le_mul_of_pos_left _ hA
  have hP : 0<(Y:ℝ) := Nat.cast_pos.mpr hY
  have hL : 0 ≤ log (A*Y:ℕ) := log_nonneg (by exact_mod_cast Nat.mul_pos hA hY)
  unfold total;rw [←tsum_mul_left,←tsum_mul_left,←( (summable hs Y).mul_left (log (A*Y:ℕ))).tsum_add (summable hv (A*Y))]
  constructor
  · apply ((summable hs Y).mul_left _).tsum_le_tsum _ (summable hv Y)
    intro n;unfold cut;split
    next h => exact mul_le_mul_of_nonneg_right (log_le_log hP (by exact_mod_cast h)) (hu n)
    next => simp
  · apply (summable hv Y).tsum_le_tsum _ (((summable hs Y).mul_left _).add (summable hv (A*Y)))
    intro n;by_cases h : Y≤n
    · simp only [cut,if_pos h]
      by_cases k : A*Y≤n
      · rw [if_pos k];linarith only [mul_nonneg hL (hu n)]
      · rw [if_neg k,add_zero];apply mul_le_mul_of_nonneg_right _ (hu n)
        exact log_le_log (Nat.cast_pos.mpr (hY.trans_le h)) (by exact_mod_cast (Nat.le_of_not_ge k))
    · simp [cut,h,show ¬A*Y≤n from fun k => h (hAY.trans k)]

#print axioms windows
end
end Arxiv.«2501.03234».ThetaLogTailWindow
