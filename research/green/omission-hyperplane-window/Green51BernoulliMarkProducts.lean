import Green51MonotoneSubsetCovariance

/-! # Generating products over independently marked sites -/

open scoped Pointwise

namespace Green51OmissionHyperplaneWindow
open Finset Green51GrowingOmissionLaw
open scoped Classical
variable {X : Type*} [DecidableEq X]

theorem expect_congr_on (p : ℝ) (T : Finset X) {f g : Finset X → ℝ}
    (same : ∀ A⊆T, f A=g A) : expect p T f=expect p T g := by
  unfold Green51GrowingOmissionLaw.expect Green39WeightedSubsetAverage.avg
  apply sum_congr rfl
  intro A ha
  rw [same A (mem_powerset.mp ha)]

theorem expect_product (p : ℝ) (T : Finset X) (f : X → ℝ) :
    expect p T (fun D => ∏ x∈D, f x)=∏ x∈T, (1-p+p*f x) := by
  induction T using Finset.induction_on with
  | empty => simp [Green51GrowingOmissionLaw.expect]
  | @insert x T out ih =>
    rw [expect_insert p out,prod_insert out]
    have h : expect p T (fun D => ∏ i∈insert x D, f i) =
        f x*expect p T (fun D => ∏ i∈D, f i) := by
      rw [←expect_scale]
      exact expect_congr_on p T fun D hD => prod_insert (fun hx => out (hD hx))
    rw [h,ih]
    ring

theorem restricted_product (D H : Finset X) :
    (∏ i∈D, (if i∈H then (2:ℝ) else 0))=(if D⊆H then (2:ℝ)^D.card else 0) := by
  by_cases h : D⊆H
  · rw [if_pos h]
    calc _ = ∏ _i∈D, (2:ℝ) := prod_congr rfl fun i hi => if_pos (h hi)
         _ = _ := by simp
  · rw [if_neg h]
    obtain ⟨i,hi,ho⟩ := Finset.not_subset.mp h
    exact prod_eq_zero hi (if_neg ho)

end Green51OmissionHyperplaneWindow

#print axioms Green51OmissionHyperplaneWindow.expect_congr_on
#print axioms Green51OmissionHyperplaneWindow.expect_product
#print axioms Green51OmissionHyperplaneWindow.restricted_product
