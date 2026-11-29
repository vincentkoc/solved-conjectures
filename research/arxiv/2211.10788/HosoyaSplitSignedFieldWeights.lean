import HosoyaSplitPrimePowerBox
import HosoyaSplitTestFieldDegrees

/-! Factorization of the signed inverse-degree weights over a finite conductor box. -/

namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset
open scoped Classical
noncomputable section

theorem weight_as_quotient (p : ℕ) {k : ℕ} (s : State k) :
    weight p s=sign s/((p:ℝ)^shortExp s*(p:ℝ)^longExp s*(p^longExp s).totient) := by
  rcases s with _|⟨i,b⟩
  · simp [weight,sign,shortExp,longExp]
  · cases b <;> simp only [weight,levelWeight,sign,shortExp,longExp,Bool.false_eq_true,if_false,if_true,←pow_add]
    · rw [show i.val+1+(i.val+1)=2*(i.val+1) by omega]
    · rw [show i.val+(i.val+1)=2*i.val+1 by omega]

variable (S : Finset Nat.Primes) {k : ℕ}

def correction (n i : ℕ) : ℕ := (if 4∣n then 2 else 1)*(if Even i ∧ 11∣n then 2 else 1)*(if 5∣n then 2 else 1)

theorem corrected_weight (f : S → State k) :
    let n := encoded S (fun l => longExp (f l))
    let i := encoded S (fun l => shortExp (f l))
    (∏ l,sign (f l))*(Module.finrank ℚ (TestField n i):ℝ)⁻¹ =
      ((correction n i:ℝ)/2)*∏ l,weight (prime S l) (f l) := by
  let n := encoded S (fun l => longExp (f l))
  let i := encoded S (fun l => shortExp (f l))
  let j := encoded S (fun l => longExp (f l)-shortExp (f l))
  have hi : 0 < i := encoded_pos S _
  have hj : 0 < j := encoded_pos S _
  have hn : 0<n := encoded_pos S _
  have eq : i*j=n := long_short S f
  let D := Module.finrank ℚ (TestField n i)
  have degree := testField_degree hi hj
  change Module.finrank ℚ (TestField (i*j) i)*correction (i*j) i=2*i^2*j*(i*j).totient at degree
  rw [show 2*i^2*j=2*i*(i*j) by ring,eq] at degree
  have deg : (D:ℝ)*(correction n i:ℝ)=2*(i:ℝ)*n*n.totient := by exact_mod_cast degree
  have ip : (0:ℝ) < i := by exact_mod_cast hi
  have np : (0:ℝ)<n := by exact_mod_cast hn
  have ph : (0:ℝ)<n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  have dp : (0:ℝ)<D := by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=TestField n i)
  have tot : (n.totient:ℝ)=∏ l : S,((prime S l^longExp (f l)).totient:ℝ) := by
    exact_mod_cast encoded_totient S (fun l => longExp (f l))
  have ci : (i:ℝ)=∏ l : S,(prime S l:ℝ)^shortExp (f l) := by simp [i,encoded]
  have cn : (n:ℝ)=∏ l : S,(prime S l:ℝ)^longExp (f l) := by simp [n,encoded]
  have w : (∏ l : S,weight (prime S l) (f l))=(∏ l,sign (f l))/((i:ℝ)*n*n.totient) := by
    simp only [weight_as_quotient,prod_div_distrib,prod_mul_distrib,←ci,←cn,←tot]
  change _*(D:ℝ)⁻¹=((correction n i:ℝ)/2)*_
  rw [w]
  field_simp
  linear_combination -(∏ l : S,sign (f l))*deg

#print axioms weight_as_quotient
#print axioms corrected_weight
end
end Arxiv.«2211.10788».HosoyaSplitDensity
