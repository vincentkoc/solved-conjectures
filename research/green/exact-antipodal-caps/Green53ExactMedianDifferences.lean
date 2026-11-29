import Green53MedianCapCardinality
import Green53RepeatedBasisCapExample
import Green53CapAffineWindows

/-! # The distribution of the exact sumset geometry over ordered bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

def geometry {K n : ℕ} (b : Fin K → Frame n) : Prop :=
  ∀ (c : Fin K → Cube n) (R : ℕ), R≤n/2+n/cap_scale K → ∀ T : Finset (Cube n),
    2*T.card<2^(n/4) →
    (∀ y : Cube n, y∈erased_uncovered b c R T+erased_uncovered b c R T ↔
      ∀ i,2*(R+1)≤n+(zeros (b i y)).card) ∧
    (omitted b c R T).card=K*∑ j∈range (2*(R+1)-n),n.choose j

theorem ordinary_caps (K : ℕ) : ∀ᶠ n : ℕ in Filter.atTop,
    (univ.filter fun b : Fin K → Frame n => ¬geometry b).card * 2^(n/8) ≤
      Fintype.card (Fin K → Frame n) := by
  classical
  filter_upwards [typical_caps K] with n hn
  apply le_trans (Nat.mul_le_mul_right _ (card_le_card ?_)) hn
  intro b hb
  refine mem_filter.mpr ⟨mem_univ _,fun good => (mem_filter.mp hb).2 ?_⟩
  intro c R rad T small
  exact ⟨exact_sumset good c R rad T small,omitted_count good c R rad T small⟩

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.geometry
#print axioms Green53ExactMedianCaps.ordinary_caps
