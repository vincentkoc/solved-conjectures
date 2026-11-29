import ThetaHardyAffineParity

/-! Uniform discrepancy for an arbitrary interval in a complete-block parity test. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyParityDiscrepancy
open ThetaHardyAffineParity

def total {c : ℕ} (a : ZMod c) (v : (ZMod c)ˣ) (b L : ℕ) : ℤ :=
  ∑ i ∈ range L,wave a v (b+i)

lemma trivial_bound {c : ℕ} (a : ZMod c) (v : (ZMod c)ˣ) (b L : ℕ) :
    |total a v b L|≤L := by
  calc |total a v b L| ≤ ∑ i ∈ range L, |wave a v (b+i)| := Finset.abs_sum_le_sum_abs ..
    _ = L := by simp [values]

lemma add_block {c : ℕ} (ho : c%2=1) (a : ZMod c) (v : (ZMod c)ˣ) (b L : ℕ) :
    total a v b (L+c)=total a v b L+1 := by
  unfold total
  rw [sum_range_add]
  simp only [← Nat.add_assoc,block ho]

theorem interval {c : ℕ} (ho : c%2=1) (a : ZMod c) (v : (ZMod c)ˣ) (b L : ℕ) :
    |(total a v b L : ℝ)-(L:ℝ)/c|≤2*c := by
  have cp : 0<(c:ℝ) := by exact_mod_cast (show 0<c by omega)
  induction L using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : c≤n
    · have h := ih (n-c) (by omega)
      have eq : n=n-c+c := (Nat.sub_add_cancel hn).symm
      have shift : total a v b n=total a v b (n-c)+1 := by
        nth_rw 1 [eq]
        exact add_block ho a v b (n-c)
      rw [shift,Int.cast_add,Int.cast_one]
      rw [show (total a v b (n-c):ℝ)+1-(n:ℝ)/c=total a v b (n-c)-((n-c:ℕ):ℝ)/c by
        rw [Nat.cast_sub hn];field_simp;ring]
      exact h
    · have h : |(total a v b n:ℝ)|≤n := by exact_mod_cast trivial_bound a v b n
      have h' : (n:ℝ)≤c := by exact_mod_cast (show n≤c by omega)
      have h'' : (n:ℝ)/c ≤ 1 := (div_le_one cp).mpr h'
      have c1 : (1:ℝ)≤c := by exact_mod_cast (show 1≤c by omega)
      have n0 : (0:ℝ)≤n := Nat.cast_nonneg _
      have l := abs_sub (total a v b n:ℝ) ((n:ℝ)/c)
      rw [abs_of_nonneg (div_nonneg n0 cp.le)] at l
      linarith only [h,h',h'',c1,l]

#print axioms interval
end Arxiv.«2501.03234».ThetaHardyParityDiscrepancy
