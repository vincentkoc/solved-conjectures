import Green51BernoulliSubsetCalculus

/-! # Positive covariance for decreasing functions of a Bernoulli subset -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Finset Green39WeightedSubsetAverage
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem expect_insert (p : ℝ) {x : X} {S : Finset X} (out : x∉S) (f : Finset X → ℝ) :
    expect p (insert x S) f=(1-p)*expect p S f+p*expect p S (fun A => f (insert x A)) :=
  (avg_insert p (1-p) out f).trans (expect_mix ..)

theorem decreasing_covariance {p : ℝ} (lo : 0≤p) (hi : p≤1) (S : Finset X)
    (f g : Finset X → ℝ) (hf : Antitone f) (hg : Antitone g) :
    expect p S f*expect p S g≤expect p S (fun A => f A*g A) := by
  induction S using Finset.induction_on generalizing f g with
  | empty => simp [expect]
  | @insert x S hx ih =>
    let f' (A : Finset X) := f (insert x A)
    let g' (A : Finset X) := g (insert x A)
    have h₀ := ih f g hf hg
    have h₁ := ih f' g' (fun _ _ h => hf (insert_subset_insert _ h))
      (fun _ _ h => hg (insert_subset_insert _ h))
    have q : 0≤1-p := sub_nonneg.mpr hi
    have df : expect p S f'≤expect p S f :=
      avg_mono lo q S fun A _ => hf (subset_insert _ A)
    have dg : expect p S g'≤expect p S g :=
      avg_mono lo q S fun A _ => hg (subset_insert _ A)
    rw [expect_insert p hx,expect_insert p hx,expect_insert p hx]
    change ((1-p)*expect p S f+p*expect p S f')*((1-p)*expect p S g+p*expect p S g')≤
      (1-p)*expect p S (fun A => f A*g A)+p*expect p S (fun A => f' A*g' A)
    have cross := mul_nonneg (mul_nonneg lo q) (mul_nonneg (sub_nonneg.mpr df) (sub_nonneg.mpr dg))
    nlinarith only [cross,mul_le_mul_of_nonneg_left h₀ q,mul_le_mul_of_nonneg_left h₁ lo]

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.expect_insert
#print axioms Green51GrowingOmissionLaw.decreasing_covariance
