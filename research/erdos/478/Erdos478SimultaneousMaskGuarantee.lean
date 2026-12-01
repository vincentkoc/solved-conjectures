import Erdos478SimultaneousPrimeMasks

/-! One mask controls both the observed counts and all estimated image
sizes in a finite, possibly overlapping, family of queries. -/
namespace Erdos478.ThinnedImages
open Finset SampledRepeats
open scoped Classical
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

omit [DecidableEq α] in
theorem chance_or (V : Finset α) {s : ℝ} (s0 : 0≤s) (s1 : s≤1) (P Q : Finset α → Prop) :
    chance V s (fun J ↦ P J ∨ Q J)≤chance V s P+chance V s Q := by
  unfold chance
  rw [show ∀ h k : Finset α → ℝ,weighted V s h+weighted V s k=weighted V s (fun J ↦ h J+k J) by
    intro h k;simp only [weighted,mul_add,sum_add_distrib]]
  apply weighted_mono V s0 s1
  intro J _
  split_ifs <;> norm_num
  tauto

omit [DecidableEq α] in
theorem exists_outside (V : Finset α) (s : ℝ) (P : Finset α → Prop) (small : chance V s P<1) :
    ∃ J⊆V,¬P J := by
  by_contra! all
  have eq : chance V s P=1 := (mask_congr V s (fun J sub ↦ if_pos (all J sub))).trans (mask_const V s 1)
  linarith

theorem schedule_cardinal {m T : ℕ} (pos : 0<m) (large : noiseScale m≤T) : 4*m^2≤T := by
  have lin : 2+2*m≤20*m^3 := by
    have one := Nat.succ_le_of_lt pos
    nlinarith [Nat.mul_self_le_mul_self one,Nat.mul_le_mul_left m (Nat.mul_self_le_mul_self one)]
  apply le_trans _ large
  calc
    4*m^2 ≤ 4*(2^m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=m))) _)
    _ = 2^(2+2*m) := by rw [pow_add,←pow_mul,Nat.mul_comm m];norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) lin

theorem uniform_queries (V : Finset α) (Q : Finset γ) (I : γ → Finset α) (f : γ → α → β)
    {m T : ℕ} (pos : 0<m) (large : noiseScale m≤T) (sub : ∀ i∈Q,I i⊆V) (long : ∀ i∈Q,T^2≤(I i).card) :
    chance V (sampleRate m) (fun J ↦ ∃ i∈Q,
      (I i).card*tolerance m≤|sparseScore m (f i) (J∩I i)-((I i).image (f i)).card| ∨
      2*(I i).card*sampleRate m≤((J∩I i).card:ℝ))≤Q.card*(3*Real.exp (-(T:ℝ))) := by
  have s0 : 0≤sampleRate m := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast pos)
  refine (finite_union V Q s0 s1 _).trans ?_
  calc
    _ ≤ ∑ _i∈Q,3*Real.exp (-(T:ℝ)) := sum_le_sum fun i hi ↦ by
      let W := I i
      let h : ℝ := W.card
      have len : (T:ℝ)^2≤h := by dsimp [h,W];exact_mod_cast long i hi
      have denom : 0<(noiseScale m:ℝ) := by unfold noiseScale;positivity
      have cap : (noiseScale m:ℝ)≤T := by exact_mod_cast large
      have card : 4*(m:ℝ)^2≤T := by exact_mod_cast schedule_cardinal pos large
      apply (chance_project (sub i hi) _ (fun J ↦ h*tolerance m≤|sparseScore m (f i) J-(W.image (f i)).card| ∨
        2*h*sampleRate m≤(J.card:ℝ))).trans_le
      apply (chance_or W s0 s1 _ _).trans
      have err := sparse_failure W (f i) pos
      have count := oversize W pos
      have ee : -h/(noiseScale m:ℝ)≤ -(T:ℝ) := by
        rw [div_le_iff₀ denom]
        nlinarith [mul_le_mul_of_nonneg_left cap (show (0:ℝ)≤T by positivity)]
      have cc : -h*(sampleRate m)^2/4≤ -(T:ℝ) := by
        have mp : 0<(m:ℝ)^2 := by positivity
        unfold sampleRate
        rw [inv_pow,←div_eq_mul_inv,div_div,div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left card (show (0:ℝ)≤T by positivity)]
      have e := err.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ee) (by norm_num : (0:ℝ)≤2))
      exact (add_le_add e (count.trans (Real.exp_le_exp.mpr cc))).trans_eq (by ring)
    _ = _ := by simp

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.chance_or
#print axioms Erdos478.ThinnedImages.exists_outside
#print axioms Erdos478.ThinnedImages.schedule_cardinal
#print axioms Erdos478.ThinnedImages.uniform_queries
