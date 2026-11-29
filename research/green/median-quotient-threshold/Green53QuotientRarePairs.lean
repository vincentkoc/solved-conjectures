import Green53SubspaceChannelCounts
import Green53QuotientTrialMoments
import Green53AffineTrialVariance

/-! # Finite variance bound grouped by the range of the difference -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [Fintype W] [AddCommGroup W] [Module F W]

theorem overlap_bounds {M h : ℕ} (large : 2≤M) (pos : 1≤h) :
    0≤overlap_probability M h ∧ overlap_probability M h≤1 := by
  have big : (2:ℝ)≤M := by exact_mod_cast large
  have hp : (1:ℝ)≤h := by exact_mod_cast pos
  have Mp : (0:ℝ)<M := by linarith
  have each : 1/(M:ℝ)≤1/2 := one_div_le_one_div_of_le (by norm_num) big
  have dis : (M:ℝ)≤(M:ℝ)*h := by nlinarith only [mul_nonneg Mp.le (sub_nonneg.mpr hp)]
  have joint := one_div_le_one_div_of_le Mp dis
  have low : (0:ℝ)≤1/((M:ℝ)*h) := by positivity
  unfold overlap_probability
  constructor <;> linarith [one_div_pos.mpr Mp]

noncomputable def class_budget (K n : ℕ) (H : Submodule F W) : ℝ :=
  if H=⊤ then 0 else (overlap_probability (Fintype.card W) (Fintype.card H)^n)^K

theorem class_nonneg {K n : ℕ} (big : 2≤Fintype.card W) (H : Submodule F W) :
    0≤class_budget K n H := by
  unfold class_budget
  split_ifs
  · rfl
  · exact pow_nonneg (pow_nonneg (overlap_bounds big Fintype.card_pos).1 _) _

noncomputable def no_trial (K n l : ℕ) (a : W) :=
  mass (fun X : Fin K→Fin n→W×Cube l => ∀ f : Fin l→W,¬bundle a f X)

theorem finite_variance (K n l : ℕ) (a : W) (big : 2≤Fintype.card W) :
    no_trial K n l a*((Fintype.card W:ℝ)^l*(mass (word_ok (n:=n) a))^K)^2 ≤
    (Fintype.card W:ℝ)^l*∑ H : Submodule F W,(Fintype.card H:ℝ)^l*class_budget K n H := by
  classical
  let A (f : Fin l→W) := bundle (K:=K) (n:=n) a f
  let dep (f g : Fin l→W) := (offset f g).range≠⊤
  letI (f g : Fin l→W) : Decidable (dep f g) := Classical.propDecidable _
  have var := dependent_pairs A (mass (word_ok (n:=n) a)^K) (single_bundle a) dep (fun f g h =>
    independent_bundle a f g (not_not.mp h))
  have one (f g : Fin l→W) :
      (if dep f g then mass (fun X => A f X ∧ A g X) else 0)≤class_budget K n (offset f g).range := by
    by_cases h : (offset f g).range=⊤
    · simp [dep,h,class_budget]
    · simpa [dep,h,class_budget,A] using dependent_bundle (K:=K) (n:=n) a f g
  apply le_trans (b:=∑ f,∑ g,if dep f g then mass (fun X => A f X ∧ A g X) else 0)
  · simpa only [no_trial,A,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow] using var
  calc
    _ ≤ ∑ f : Fin l→W,∑ g : Fin l→W,class_budget K n (offset f g).range :=
      sum_le_sum fun f _ => sum_le_sum fun g _ => one f g
    _ ≤ ∑ _f : Fin l→W,∑ H : Submodule F W,(Fintype.card H:ℝ)^l*class_budget K n H :=
      sum_le_sum fun f _ => group_sum f _ (class_nonneg big)
    _ = _ := by simp [Fintype.card_pi]

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.overlap_bounds
#print axioms Green53MedianQuotientThreshold.class_budget
#print axioms Green53MedianQuotientThreshold.class_nonneg
#print axioms Green53MedianQuotientThreshold.no_trial
#print axioms Green53MedianQuotientThreshold.finite_variance
