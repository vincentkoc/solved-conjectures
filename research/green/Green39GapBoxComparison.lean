import Green39SignedGapTests
import Mathlib

/-! # Uniform comparison of joint gap tests with an exponential spacing tail -/

open Finset Green39SignedGapTests Green39HoleGapMarginal
open scoped Classical

namespace Green39GapBoxComparison

variable {ι J : Type*} [Fintype J]

def cost (m t : ℕ) (b : Fin 3) := left m t b + right t b

noncomputable def transform (J : Type*) [Fintype J] (m t : ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ b : J → Fin 3, (∏ i, sign (b i)) * w (∑ a, thresholds m t b a)

theorem total_cost (m t : ℕ) (b : J → Fin 3) :
    (∑ a, thresholds m t b a) = ∑ i, cost m t (b i) := by
  simp [Fintype.sum_sum_type, thresholds, cost, sum_add_distrib]

theorem envelope {m t : ℕ} (inside : t < m) (b : J → Fin 3) :
    Fintype.card J*(m-1) ≤ (∑ a, thresholds m t b a) ∧
      (∑ a, thresholds m t b a) ≤ Fintype.card J*(m+t) := by
  have limits (i : J) : m-1 ≤ cost m t (b i) ∧ cost m t (b i) ≤ m+t := by
    generalize b i = u
    fin_cases u <;> simp [cost,left,right] <;> omega
  rw [total_cost]
  constructor
  · simpa using (sum_le_sum (s:=univ) fun i _ => (limits i).1)
  · simpa using (sum_le_sum (s:=univ) fun i _ => (limits i).2)

theorem exponential (J : Type*) [Fintype J] {m t : ℕ} (inside : t < m) (r : ℝ) :
    transform J m t (fun v => r^v) = (r^m+r^(m-1)-r^(m+t))^(Fintype.card J) := by
  have scalar : (∑ b : Fin 3, sign b*r^(cost m t b)) = r^m+r^(m-1)-r^(m+t) := by
    simp [Fin.sum_univ_three, sign, cost, left, right, show m-t-1+t=m-1 by omega, sub_eq_add_neg]
  rw [← scalar]
  change (∑ b : J → Fin 3, (∏ i, sign (b i)) * r^(∑ a, thresholds m t b a)) = _
  rw [show (∑ b : Fin 3, sign b*r^(cost m t b))^(Fintype.card J) =
    ∏ _i : J, (∑ b : Fin 3, sign b*r^(cost m t b)) by simp]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro b _
  rw [total_cost, prod_mul_distrib, prod_pow_eq_pow_sum]

theorem error (J : Type*) [Fintype J] {m t : ℕ} (inside : t < m) (w : ℕ → ℝ) (r η : ℝ)
    (approximation : ∀ v, Fintype.card J*(m-1) ≤ v → v ≤ Fintype.card J*(m+t) →
      |w v-r^v| ≤ η) :
    |transform J m t w-(r^m+r^(m-1)-r^(m+t))^(Fintype.card J)| ≤ 3^(Fintype.card J)*η := by
  rw [← exponential J inside r]
  unfold transform
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have signs (b : Fin 3) : |sign b|=(1:ℝ) := by by_cases h : b=2 <;> simp [sign,h]
  calc
    _ ≤ ∑ _b : J → Fin 3, η := by
      apply sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul, abs_prod]
      simp only [signs,prod_const_one,one_mul]
      exact approximation _ (envelope inside b).1 (envelope inside b).2
    _ = _ := by simp [nsmul_eq_mul]

theorem probability [Fintype ι] [DecidableEq ι] (e : J ⊕ J ↪ ι) (n m t : ℕ)
    (room : ∀ b : J → Fin 3, (∑ a, thresholds m t b a) ≤ n) :
    ((((univ : Finset ι).finsuppAntidiag n).filter (fun f =>
      ∀ i, obstruction m t (f (e (.inl i))) (f (e (.inr i))))).card:ℝ) /
      (Green39HoleGapMarginal.tail (Fintype.card ι) n 0 : ℝ) =
        transform J m t (fun v => (Green39HoleGapMarginal.tail (Fintype.card ι) n v:ℝ) /
          (Green39HoleGapMarginal.tail (Fintype.card ι) n 0 : ℝ)) := by
  rw [exact_count e n m t room, sum_div]
  unfold transform
  apply sum_congr rfl
  intro b _
  ring

#print axioms probability
#print axioms envelope
#print axioms exponential
#print axioms error

end Green39GapBoxComparison
