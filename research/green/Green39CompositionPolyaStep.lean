import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # An add-one coupling for uniform weak compositions -/

open Finset
open scoped Classical

namespace Green39CompositionPolyaStep

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def layer (I : Type*) [Fintype I] [DecidableEq I] (n : ℕ) :=
  (univ : Finset I).finsuppAntidiag n

noncomputable def bump (i : I) (f : I →₀ ℕ) := f+Finsupp.single i 1

theorem mass {n : ℕ} {f : I →₀ ℕ} : f∈layer I n ↔ ∑ i,f i=n := by
  simp [layer,mem_finsuppAntidiag]

theorem mass_bump (i : I) (f : I →₀ ℕ) : ∑ j,(bump i f) j=(∑ j,f j)+1 := by
  simp [bump,sum_add_distrib,Finsupp.single_apply]

theorem image (n : ℕ) (i : I) :
    (layer I n).image (bump i)=(layer I (n+1)).filter (fun y => 0<y i) := by
  ext y
  simp only [mem_image,mem_filter,mass]
  constructor
  · rintro ⟨f,hf,rfl⟩
    exact ⟨by rw [mass_bump,hf],by simp [bump]⟩
  · rintro ⟨hy,hpos⟩
    let f := y-Finsupp.single i 1
    have restore : bump i f=y := tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hpos)
    have total := mass_bump i f
    rw [restore,hy] at total
    exact ⟨f,by omega,restore⟩

/-- The incoming weight at a composition is its selected coordinate. -/
theorem transport (n : ℕ) (i : I) (w : (I →₀ ℕ) → ℝ) :
    (∑ f∈layer I n, ((f i:ℝ)+1)*w (bump i f)) =
      ∑ y∈layer I (n+1), (y i:ℝ)*w y := by
  classical
  calc
    _ = ∑ y∈(layer I n).image (bump i), (y i:ℝ)*w y := by
      rw [sum_image]
      · simp [bump]
      · exact fun f _ g _ eq => add_right_cancel eq
    _ = _ := by
      rw [image,sum_filter]
      apply sum_congr rfl
      intro y _
      by_cases pos : 0<y i
      · simp [pos]
      · simp [show y i=0 by omega]

theorem balance (n : ℕ) (w : (I →₀ ℕ) → ℝ) :
    (∑ f∈layer I n, ∑ i, ((f i:ℝ)+1)*w (bump i f)) =
      ((n:ℝ)+1)*(∑ y∈layer I (n+1), w y) := by
  rw [sum_comm]
  simp_rw [transport]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro y hy
  rw [←sum_mul]
  congr 1
  exact_mod_cast (mass.mp hy)

theorem outgoing (n : ℕ) (w : (I →₀ ℕ) → ℝ) :
    (∑ f∈layer I n, ∑ i : I, ((f i:ℝ)+1)*w f) =
      ((n:ℝ)+Fintype.card I)*(∑ f∈layer I n, w f) := by
  rw [mul_sum]
  apply sum_congr rfl
  intro f hf
  rw [←sum_mul,sum_add_distrib]
  simp only [sum_const,card_univ,nsmul_one]
  congr 2
  exact_mod_cast mass.mp hf

theorem step (n : ℕ) (w : (I →₀ ℕ) → ℝ) (inc : Monotone w) :
    ((n:ℝ)+Fintype.card I)*(∑ f∈layer I n, w f) ≤
      ((n:ℝ)+1)*(∑ y∈layer I (n+1), w y) := by
  rw [←outgoing,←balance]
  apply sum_le_sum
  intro f _
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (inc (le_add_of_nonneg_right zero_le)) (by positivity)

theorem populations (n : ℕ) :
    ((n:ℝ)+Fintype.card I)*((layer I n).card:ℝ) =
      ((n:ℝ)+1)*((layer I (n+1)).card:ℝ) := by
  have h := balance n (fun _ : I →₀ ℕ => (1:ℝ))
  have o := outgoing n (fun _ : I →₀ ℕ => (1:ℝ))
  simp only [sum_const,nsmul_one] at h o
  exact o.symm.trans h

noncomputable def mean (n : ℕ) (w : (I →₀ ℕ) → ℝ) := (∑ f∈layer I n,w f)/(layer I n).card

theorem pos [Nonempty I] (n : ℕ) : 0<(layer I n).card := by
  rw [layer,card_finsuppAntidiag_nat_eq_choose,card_univ]
  have := Fintype.card_pos (α:=I)
  exact Nat.choose_pos (by omega)

theorem mean_mono [Nonempty I] (w : (I →₀ ℕ) → ℝ) (inc : Monotone w) :
    Monotone (fun n => mean n w) := by
  apply monotone_nat_of_le_succ
  intro n
  have h := step n w inc
  have d := populations (I:=I) n
  have dp : 0 < ((layer I n).card:ℝ) := by exact_mod_cast pos (I:=I) n
  have dq : 0 < ((layer I (n+1)).card:ℝ) := by exact_mod_cast pos (I:=I) (n+1)
  rw [mean,mean,div_le_div_iff₀ dp dq]
  apply (mul_le_mul_iff_right₀ (show (0:ℝ)<n+1 by positivity)).mp
  calc
    _ = (∑ f∈layer I n,w f)*(((n:ℝ)+1)*(layer I (n+1)).card) := by ring
    _ = (((n:ℝ)+Fintype.card I)*(∑ f∈layer I n,w f))*(layer I n).card := by rw [←d]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right h dp.le]

#print axioms image
#print axioms transport
#print axioms balance
#print axioms step
#print axioms populations
#print axioms mean_mono

end Green39CompositionPolyaStep
