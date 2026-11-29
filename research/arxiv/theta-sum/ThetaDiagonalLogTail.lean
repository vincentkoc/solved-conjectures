import ThetaDiagonalConstant

/-! A telescoping majorant for logarithmically weighted odd inverse squares. -/
namespace Arxiv.«2501.03234».ThetaDiagonalLogTail
open Filter Finset Real
noncomputable section

def term (x : ℝ) := (1+log x)/x^2
def major (x : ℝ) := (2+log x)/x

theorem step {x : ℝ} (h : 1≤x) : term x ≤ 2*(major x-major (x+2)) := by
  have hx : 0<x := by linarith
  have hx' : 0<x+2 := by linarith
  have ht := log_le_sub_one_of_pos (div_pos hx' hx)
  rw [log_div hx'.ne' hx.ne',show (x+2)/x-1=2/x by field_simp;ring,le_div_iff₀ hx] at ht
  have hl := log_nonneg h
  have hm : 2*(1+log x)/(x*(x+2))≤ major x-major (x+2) := by
    unfold major
    field_simp
    nlinarith only [ht]
  apply (le_trans _ (mul_le_mul_of_nonneg_left hm (show 0≤(2:ℝ) by norm_num)))
  unfold term
  field_simp
  nlinarith only [h]

def odds (n : ℕ) : ℝ := 2*(n:ℝ)+1

theorem finite_tail (a n : ℕ) : ∑ i∈range n,term (odds (a+i))≤2*major (odds a) := by
  have h (i : ℕ) : term (odds (a+i))≤2*(major (odds (a+i))-major (odds (a+(i+1)))) := by
    rw [show odds (a+(i+1))=odds (a+i)+2 by dsimp [odds];push_cast;ring]
    exact step (by dsimp [odds];linarith only [Nat.cast_nonneg (a+i) (α:=ℝ)])
  have H := sum_le_sum (s:=range n) (fun i _ => h i)
  rw [←mul_sum,sum_range_sub'] at H
  simp only [Nat.add_zero] at H
  have hm : 0≤ major (odds (a+n)) := by
    have h1 : 1≤odds (a+n) := by dsimp [odds];linarith only [Nat.cast_nonneg (a+n) (α:=ℝ)]
    unfold major
    exact div_nonneg (by linarith [log_nonneg h1]) (by linarith)
  linarith only [H,hm]

theorem positive (n : ℕ) : 0≤term (odds n) := by
  have h1 : 1≤odds n := by dsimp [odds];linarith only [Nat.cast_nonneg n (α:=ℝ)]
  unfold term
  exact div_nonneg (by linarith [log_nonneg h1]) (sq_nonneg _)

theorem summable_shift (a : ℕ) : Summable (fun i : ℕ => term (odds (a+i))) :=
  summable_of_sum_range_le (fun i => positive (a+i)) (finite_tail a)

theorem tail (a : ℕ) : (∑' i : ℕ,term (odds (a+i)))≤2*major (odds a) :=
  le_of_tendsto (summable_shift a).hasSum.tendsto_sum_nat (Eventually.of_forall (finite_tail a))

#print axioms tail
end
end Arxiv.«2501.03234».ThetaDiagonalLogTail
