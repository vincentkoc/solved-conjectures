import Erdos478LogarithmicSampleBudgets
import Erdos478SimultaneousMaskGuarantee

/-! One shared mask controls a finite query family. Both tails use
the same logarithmic smoothing degree and the same underlying reads. -/
namespace Erdos478.BinomialReadout
open Finset
open scoped Classical
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

theorem size_tail (V : Finset α) {s : ℝ} (lo : 0≤s) (hi : s≤1) :
    ThinnedImages.chance V s (fun J ↦ 2*V.card*s≤(J.card:ℝ))≤Real.exp (-(V.card:ℝ)*s^2/4) := by
  have h := ThinnedImages.upper_tail V lo hi (by norm_num : (1:ℝ)≤1) lo hi _ (ThinnedImages.size_steps V)
  simpa only [ThinnedImages.mean_size,←two_mul,mul_assoc,one_pow,mul_one] using h

theorem read_budget {k : ℕ} (kp : 0<k) : 4*k^2≤threshold k := by
  have le : k≤2^k := Nat.lt_two_pow_self.le
  have c : 4≤4^k := Nat.le_pow kp
  calc
    _ ≤ 4^k*(2^k)^2 := by gcongr
    _ = (16:ℕ)^k := by rw [show (16:ℕ)=4*2^2 by decide,mul_pow,←pow_mul,←pow_mul,Nat.mul_comm k]
    _ ≤ _ := Nat.pow_le_pow_left (by decide : 16≤1024) _

theorem family_failure (V : Finset α) (Q : Finset γ) (I : γ → Finset α) (f : γ → α → β)
    {m k T : ℕ} (pos : 0<m) (fit : 2*m≤k) {s : ℝ} (floorRate : rate k m≤s) (sh : s≤1/2) (large : threshold k≤T)
    (sub : ∀ i∈Q,I i⊆V) (long : ∀ i∈Q,T^2≤(I i).card) :
    ThinnedImages.chance V s (fun J ↦ ∃ i∈Q,
      (I i).card*ThinnedImages.tolerance m≤|estimate s k (f i) (J∩I i)-((I i).image (f i)).card| ∨
      2*(I i).card*s≤((J∩I i).card:ℝ))≤Q.card*(3*Real.exp (-(T:ℝ))) := by
  have sp := (rate_range pos fit).1.trans_le floorRate
  have su : s≤1 := by linarith
  refine (ThinnedImages.finite_union V Q sp.le su _).trans ?_
  calc
    _ ≤ ∑ _i∈Q,3*Real.exp (-(T:ℝ)) := sum_le_sum fun i hi ↦ by
      let W := I i
      let h : ℝ := W.card
      have len : (T:ℝ)^2≤h := by dsimp [h,W];exact_mod_cast long i hi
      have cap : (threshold k:ℝ)≤T := by exact_mod_cast large
      have den : 0<(threshold k:ℝ) := by unfold threshold;positivity
      have rb : 4*(k:ℝ)^2≤T := by exact_mod_cast (read_budget (show 0<k by omega)).trans large
      apply (ThinnedImages.chance_project (sub i hi) _ (fun J ↦ h*ThinnedImages.tolerance m≤
        |estimate s k (f i) J-(W.image (f i)).card| ∨ 2*h*s≤(J.card:ℝ))).trans_le
      apply (ThinnedImages.chance_or W sp.le su _ _).trans
      have ee : -h/(threshold k:ℝ)≤ -(T:ℝ) := by
        rw [div_le_iff₀ den]
        nlinarith [mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg T)]
      have card₀ : -h*(rate k m)^2/4≤ -(T:ℝ) := by
        have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
        have mp : (1:ℝ)≤m := by exact_mod_cast pos
        unfold rate
        rw [div_pow,mul_div_assoc',div_div,div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left rb (Nat.cast_nonneg T),
          mul_le_mul_of_nonneg_left (one_le_pow₀ mp (n:=2)) (show 0≤h by positivity)]
      have rateSq := pow_le_pow_left₀ (rate_range pos fit).1.le floorRate 2
      have card : -h*s^2/4≤ -(T:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left rateSq (show 0≤h by positivity)]
      have err := (single_error W (f i) pos fit floorRate sh).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ee) (by norm_num))
      exact (add_le_add err ((size_tail W sp.le su).trans (Real.exp_le_exp.mpr card))).trans_eq (by ring)
    _ = _ := by simp

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.size_tail
#print axioms Erdos478.BinomialReadout.read_budget
#print axioms Erdos478.BinomialReadout.family_failure
