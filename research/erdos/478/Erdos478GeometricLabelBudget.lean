import Erdos478FiniteWeightedInformation

/-! # An explicit subprobability on three integer labels -/
namespace Erdos478.WeightedInformation
open Finset
noncomputable section

abbrev Label := ℕ × ℕ × ℕ

def geometric (r : ℝ) (k : ℕ) := (1-r)*r^k

def code (r : ℝ) (z : Label) :=
  geometric r z.1 * (geometric r z.2.1 * geometric r z.2.2)

theorem geometric_pos {r : ℝ} (hr : 0<r) (hr' : r<1) (k : ℕ) : 0<geometric r k :=
  mul_pos (sub_pos.mpr hr') (pow_pos hr _)

theorem code_pos {r : ℝ} (hr : 0<r) (hr' : r<1) (z : Label) : 0<code r z :=
  mul_pos (geometric_pos hr hr' _) (mul_pos (geometric_pos hr hr' _) (geometric_pos hr hr' _))

theorem geometric_sum (r : ℝ) (n : ℕ) :
    ∑ k∈range n, geometric r k=1-r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,pow_succ]
    unfold geometric
    ring

/-- Every finite set of occupied labels has total geometric mass at most one. -/
theorem code_sum {r : ℝ} (hr : 0<r) (hr' : r<1) (s : Finset Label) :
    ∑ z∈s,code r z≤1 := by
  let n := s.sup (fun z => z.1+z.2.1+z.2.2)+1
  let d := range n
  have incl : s⊆d ×ˢ (d ×ˢ d) := by
    intro z hz
    have h := le_sup (s:=s) (f:=fun z : Label => z.1+z.2.1+z.2.2) hz
    change z∈range n ×ˢ (range n ×ˢ range n)
    simp only [mem_product,mem_range]
    dsimp [n]
    omega
  have bound := sum_le_sum_of_subset_of_nonneg (f:=code r) incl
    (fun z _ _ => (code_pos hr hr' z).le)
  let a := ∑ k∈d,geometric r k
  have eval : ∑ z∈d ×ˢ (d ×ˢ d),code r z = a*(a*a) := by
    simp only [sum_product,code,←mul_sum,←sum_mul,a]
  have ha : 0≤a := sum_nonneg fun k _ => (geometric_pos hr hr' k).le
  have hb : a≤1 := by
    dsimp [a,d]
    rw [geometric_sum]
    linarith only [pow_pos hr n]
  have sq : a*a≤1 := by simpa using mul_le_mul hb hb ha (by norm_num : (0:ℝ)≤1)
  rw [eval] at bound
  exact bound.trans (by simpa using mul_le_mul hb sq (mul_nonneg ha ha) (by norm_num : (0:ℝ)≤1))

#print axioms code_sum
end
end Erdos478.WeightedInformation
