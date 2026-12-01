import Green38ShiftedHandleNorm
import Mathlib

/-! Logarithmic consequences of a one-letter handle tilt. -/

namespace Green38ProductMarginalEntropy

open Finset Real

theorem sum_log_bound {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (v : ι → ℝ)
    (hv : ∀ x ∈ A, 0 < v x) {D : ℝ} (hD : 0 < D) (h : ∑ x ∈ A, v x ≤ D) :
    (A.card:ℝ)*Real.log A.card + ∑ x ∈ A, Real.log (v x) ≤ (A.card:ℝ)*Real.log D := by
  have hm : 0 < (A.card:ℝ) := by exact_mod_cast hA.card_pos
  have he (x) (hx : x ∈ A) : Real.log A.card + Real.log (v x) - Real.log D ≤
      (A.card:ℝ)/D * v x - 1 := by
    have hz := Real.log_le_sub_one_of_pos (div_pos (mul_pos hm (hv _ hx)) hD)
    rw [Real.log_div (mul_pos hm (hv _ hx)).ne' hD.ne',Real.log_mul hm.ne' (hv _ hx).ne'] at hz
    convert hz using 1
    ring
  have hs := Finset.sum_le_sum he
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,
    nsmul_eq_mul,mul_one] at hs
  have he' : ∑ x ∈ A, (A.card:ℝ)/D * v x ≤ A.card := by
    rw [← Finset.mul_sum]
    calc
      _ ≤ (A.card:ℝ)/D * D := mul_le_mul_of_nonneg_left h (div_nonneg hm.le hD.le)
      _ = _ := div_mul_cancel₀ _ hD.ne'
  linarith

theorem unit_log_lower {y : ℝ} (hy : -(1/2:ℝ) ≤ y) :
    y-2*y^2 ≤ Real.log (1+y) := by
  have hp : 0 < 1+y := by linarith
  apply le_trans _ (Real.one_sub_inv_le_log_of_pos hp)
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  rw [inv_eq_one_div,div_le_iff₀ hp]
  nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1+2*y by linarith)]

theorem integer_score {b : ℝ} (hb : b=-1 ∨ b=6) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    t*b-72*t^2 ≤ Real.log (1+t*b) := by
  have h : -(1/2:ℝ) ≤ t*b := by rcases hb with rfl|rfl <;> linarith
  apply le_trans _ (unit_log_lower h)
  rcases hb with rfl|rfl <;> nlinarith [sq_nonneg t]

theorem average_squared_bias {S : Type*} [Fintype S] (p : S → ℝ)
    (hs : Fintype.card S = 7) (hm : ∑ x, p x = 1) {a : S} (ha : ∀ x, p x ≤ p a) :
    (∑ x, |p x - 1/7|)^2 ≤ 4*(7*p a-1)^2 := by
  have he : (∑ x, (p x-1/7)) = 0 := by simp [Finset.sum_sub_distrib,hm,hs]
  have hu : (∑ _x : S, (p a-1/7)) = 7*p a-1 := by simp [hs]
  have hp : 0 ≤ 7*p a-1 := by
    rw [← hu,← he]
    exact Finset.sum_le_sum fun x _ => sub_le_sub_right (ha x) _
  have ht (x : S) : |p x-1/7| ≤ 2*(p a-1/7)-(p x-1/7) := by
    apply abs_le.mpr
    constructor <;> linarith [ha x,hp]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => ht x)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,hu,he,sub_zero] at hsum
  have hn : 0 ≤ ∑ x, |p x-1/7| := Finset.sum_nonneg fun x _ => abs_nonneg _
  have hsq := sq_le_sq' (by linarith : -(2*(7*p a-1)) ≤ ∑ x, |p x-1/7|) hsum
  nlinarith


theorem log_budget {α ι : Type*} [Fintype ι] (A : Finset α) (hA : A.Nonempty)
    (b : ι → α → ℝ) (hb : ∀ i x, b i x = -1 ∨ b i x = 6) (t : ι → ℝ)
    (ht : ∀ i, 0 ≤ t i) (ht' : ∀ i, t i ≤ 1/2) (γ C : ℝ) (hγ : 0 < γ) (hC : 0 ≤ C)
    (hbudget : (∑ x ∈ A, ∏ i, γ*(1+t i*b i x)^2) ≤ ∏ i, (1+C*t i^2)) :
    Real.log A.card + ∑ i, (2*t i*((∑ x ∈ A, b i x)/A.card) - (C+144)*t i^2) ≤
      -(Fintype.card ι:ℝ)*Real.log γ := by
  classical
  let m : ℝ := A.card
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hA.card_pos
  have hf (i x) : 0 < 1+t i*b i x := by
    rcases hb i x with r|r <;> rw [r] <;> linarith [ht i,ht' i]
  have hd (i) : 0 < 1+C*t i^2 := by positivity
  have ho (x : α) : 0 < ∏ i, γ*(1+t i*b i x)^2 :=
    Finset.prod_pos fun i _ => mul_pos hγ (pow_pos (hf i x) _)
  have hlog := sum_log_bound A hA _ (fun x _ => ho x) (Finset.prod_pos fun i _ => hd i) hbudget
  have he (x : α) : Real.log (∏ i, γ*(1+t i*b i x)^2) =
      ∑ i, (Real.log γ + 2*Real.log (1+t i*b i x)) := by
    rw [Real.log_prod (fun i _ => (mul_pos hγ (pow_pos (hf i x) _)).ne')]
    apply Finset.sum_congr rfl
    intro i _
    rw [Real.log_mul hγ.ne' (pow_pos (hf i x) _).ne',Real.log_pow]
    norm_num
  simp_rw [he] at hlog
  rw [Real.log_prod (fun i _ => (hd i).ne')] at hlog
  have hlow (i : ι) :
      m*Real.log γ+2*t i*(∑ x ∈ A, b i x)-m*(144*t i^2) ≤
        ∑ x ∈ A, (Real.log γ+2*Real.log (1+t i*b i x)) := by
    have H := Finset.sum_le_sum (s := A) (fun x _ =>
      add_le_add_right (mul_le_mul_of_nonneg_left (integer_score (hb i x) (ht i) (ht' i))
        (by norm_num : (0:ℝ)≤2)) (Real.log γ))
    simp only [mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
      ← Finset.mul_sum] at H ⊢
    dsimp [m] at *
    linarith
  have htot := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hlow i
  rw [Finset.sum_comm] at hlog
  have hupper (i) : Real.log (1+C*t i^2) ≤ C*t i^2 := by
    simpa using Real.log_le_sub_one_of_pos (hd i)
  have hi := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s:=Finset.univ) fun i _ => hupper i) hm.le
  have hall : m*Real.log m + ∑ i, (m*Real.log γ+2*t i*(∑ x ∈ A, b i x)-m*(144*t i^2)) ≤
      m * ∑ i, C*t i^2 := ((add_le_add_right htot _).trans hlog).trans hi
  apply le_of_mul_le_mul_left (a := m) _ hm
  rw [mul_add,Finset.mul_sum]
  have hr (i : ι) : m*(2*t i*((∑ x ∈ A, b i x)/A.card) - (C+144)*t i^2) =
      (m*Real.log γ+2*t i*(∑ x ∈ A, b i x)-m*(144*t i^2)) - m*Real.log γ - m*(C*t i^2) := by
    change m*(2*t i*((∑ x ∈ A, b i x)/m) - (C+144)*t i^2) = _
    field_simp
    ring
  simp_rw [hr]
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,Finset.sum_const,← Finset.mul_sum]
  change m*Real.log m + _ ≤ _
  simp only [Finset.card_univ,nsmul_eq_mul]
  linarith

end Green38ProductMarginalEntropy
