import Green51BernoulliMarkProducts

/-! # Twice-weighted counts inside at most half the sites -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem tilt_identity (p : ℝ) (T H : Finset X) :
    expect p T (fun D => if D⊆H then (2:ℝ)^D.card else 0) =
      (1+p)^(T∩H).card*(1-p)^(T\H).card := by
  simp_rw [←restricted_product]
  rw [expect_product]
  have change_each (i : X) : 1-p+p*(if i∈H then (2:ℝ) else 0) =
      if i∈H then 1+p else 1-p := by by_cases h : i∈H <;> simp [h] <;> ring
  simp_rw [change_each]
  rw [prod_ite]
  have inc : T.filter (fun i => i∈H)=T∩H := by ext; simp
  have exc : T.filter (fun i => i∉H)=T\H := by ext; simp
  simp [inc,exc]

theorem balanced_powers {p : ℝ} (lo : 0≤p) (hi : p≤1) {a b : ℕ} (h : a≤b+1) :
    (1+p)^a*(1-p)^b≤2 := by
  have sp : 0≤1-p := sub_nonneg.mpr hi
  have ap : 1≤1+p := by linarith
  have one : (1+p)*(1-p)≤1 := by nlinarith [sq_nonneg p]
  have both : 0≤(1+p)*(1-p) := mul_nonneg (zero_le_one.trans ap) sp
  calc _ ≤ (1+p)^(b+1)*(1-p)^b :=
             mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ap h) (pow_nonneg sp b)
       _ = ((1+p)*(1-p))^b*(1+p) := by rw [mul_pow,pow_succ]; ring
       _ ≤ 1*(1+p) := mul_le_mul_of_nonneg_right (pow_le_one₀ both one) (zero_le_one.trans ap)
       _ ≤ _ := by linarith

theorem tilt_bound {p : ℝ} (lo : 0≤p) (hi : p≤1) (T H : Finset X)
    (half : (T∩H).card≤(T\H).card+1) :
    expect p T (fun D => if D⊆H then (2:ℝ)^D.card else 0)≤2 := by
  rw [tilt_identity]
  exact balanced_powers lo hi half

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.tilt_identity
#print axioms Green51OmissionHyperplaneWindow.balanced_powers
#print axioms Green51OmissionHyperplaneWindow.tilt_bound
