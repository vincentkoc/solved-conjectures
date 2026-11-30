import Green51CayleyRectangleMass
import Green51FiniteMassComparison
import Green51SliceEventMass

/-! # Finite-event counts on a pair of sets in the binary cube -/

open scoped Pointwise

open Finset Green53BasisHoles Green51PopularLayers Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

noncomputable def rect_event {n : ℕ} (A U V : Finset (Cube n)) (J : Finset ℕ) : ℝ :=
  (∑ x∈U,∑ y∈V, if mark A (x+y)∈J then (1:ℝ) else 0)/((2:ℝ)^n)^2

theorem event_sum {n : ℕ} (A U V : Finset (Cube n)) (J : Finset ℕ) :
    ∑ j∈J,rect_atom A U V j=rect_event A U V J := by
  unfold rect_atom rect_event
  rw [←sum_div]
  congr 1
  rw [sum_comm];apply sum_congr rfl;intro x _;rw [sum_comm]
  apply sum_congr rfl;intro y _
  simp [atom_test]

theorem event_pairs {n : ℕ} (A U V : Finset (Cube n)) (J : Finset ℕ) :
    rect_event A U V J=(((U ×ˢ V).filter fun p => (representatives A (p.1+p.2)).card/2∈J).card:ℝ)/((2:ℝ)^n)^2 := by
  classical
  unfold rect_event mark
  have h := @Finset.card_filter (Cube n×Cube n) (fun p => (representatives A (p.1+p.2)).card/2∈J) _ (U×ˢ V)
  rw [h,sum_product]
  push_cast
  rfl

theorem rect_capacity {n : ℕ} (A U V : Finset (Cube n)) (J : Finset ℕ) :
    (∑ j∈J,rect_atom A U V j)≤area U V := by
  rw [event_sum,event_pairs,area]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast ((card_filter_le ..).trans_eq (card_product U V))

theorem area_bounds {n : ℕ} (U V : Finset (Cube n)) : 0≤area U V ∧ area U V≤1 := by
  have up (S : Finset (Cube n)) : (S.card:ℝ)≤(2:ℝ)^n := by
    exact_mod_cast ((card_le_univ S).trans_eq (show Fintype.card (Cube n)=2^n by simp [Cube]))
  unfold area
  constructor
  · positivity
  rw [div_le_one (by positivity),sq]
  exact mul_le_mul (up U) (up V) (by positivity) (by positivity)

theorem scaled_events {I : Type*} [DecidableEq I] (p q : I→ℝ)
    (pp : ∀ i,0≤p i) (qp : ∀ i,0≤q i) {M : ℝ} (mp : 0≤M) (cap : M≤1)
    (pc : ∀ J : Finset I, (∑ i∈J,p i)≤M) (qc : ∀ J : Finset I,(∑ i∈J,q i)≤1)
    (K : Finset I) {η δ : ℝ} (ep : 0≤η) (dp : 0≤δ)
    (close : ∀ i∈K, |p i-M*q i|≤η) (tail : 1-δ≤∑ i∈K,q i) (J : Finset I) :
    |(∑ i∈J,p i)-M*(∑ i∈J,q i)|≤δ+2*K.card*η := by
  rcases eq_or_lt_of_le mp with h|pos
  · subst M
    have zero := le_antisymm (pc J) (sum_nonneg fun i _ => pp i)
    rw [zero,zero_mul,sub_zero,abs_zero];positivity
  have b := finite_mass_comparison (fun i => p i/M) q (fun i => div_nonneg (pp i) pos.le) qp
    (fun J => by rw [←sum_div,div_le_one pos];exact pc J) qc K (div_nonneg ep pos.le)
    (fun i hi => by
      rw [show p i/M-q i=(p i-M*q i)/M by field_simp,abs_div,abs_of_pos pos]
      exact div_le_div_of_nonneg_right (close i hi) pos.le) tail J
  rw [←sum_div] at b
  have equiv : |(∑ i∈J,p i)/M-(∑ i∈J,q i)|=|(∑ i∈J,p i)-M*(∑ i∈J,q i)|/M := by
    have h : (∑ i∈J,p i)/M-(∑ i∈J,q i)=((∑ i∈J,p i)-M*(∑ i∈J,q i))/M := by field_simp
    rw [h,abs_div,abs_of_pos pos]
  rw [equiv,div_le_iff₀ pos] at b
  apply b.trans
  have eq : (δ+2*(K.card:ℝ)*(η/M))*M=δ*M+2*(K.card:ℝ)*η := by field_simp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left cap dp]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.rect_event
#print axioms Green51PoissonCayleyMixing.event_sum
#print axioms Green51PoissonCayleyMixing.event_pairs
#print axioms Green51PoissonCayleyMixing.rect_capacity
#print axioms Green51PoissonCayleyMixing.area_bounds
#print axioms Green51PoissonCayleyMixing.scaled_events
