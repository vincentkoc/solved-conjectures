import Green51FiniteIncidenceMoments
import Mathlib.Data.Finset.Powerset

/-! # Factorial moments of a prescribed set in a uniform sample -/

open scoped Pointwise

open Finset Green51BalancedOmissions
namespace Green51CrossSumProfiles
open scoped Classical
variable {V : Type*} [DecidableEq V]

theorem slice_event (E : Finset V) (s : ℕ) (C : Finset V → Prop) [DecidablePred C] :
    event_mean (fun A : ↥(E.powersetCard s) => C A.val)=
      (((E.powersetCard s).filter C).card:ℝ)/(E.card.choose s:ℝ) := by
  classical
  unfold event_mean finite_mean
  rw [Fintype.card_coe,card_powersetCard]
  congr 1
  let f (A : Finset V) : ℝ := if C A then 1 else 0
  calc _ = ∑ A : ↥(E.powersetCard s), f A.val := by
             apply sum_congr rfl
             intro A _
             by_cases h : C A.val <;> simp [f,h]
       _ = _ := by rw [sum_coe_sort (E.powersetCard s) f];simp [f,←sum_filter]

theorem fixed_inclusion {E T : Finset V} (inside : T⊆E) {s : ℕ} (room : s≤E.card) (small : T.card≤ s) :
    event_mean (fun A : ↥(E.powersetCard s) => T⊆A.val)=(s.choose T.card:ℝ)/(E.card.choose T.card:ℝ) := by
  rw [slice_event,card_filter_powersetCard_subset T E s inside small]
  have d₁ : 0<(E.card.choose s:ℝ) := by exact_mod_cast Nat.choose_pos room
  have d₂ : 0<(E.card.choose T.card:ℝ) := by exact_mod_cast Nat.choose_pos (small.trans room)
  rw [div_eq_div_iff (ne_of_gt d₁) (ne_of_gt d₂)]
  exact_mod_cast (by simpa [mul_comm] using (Nat.choose_mul (n:=E.card) small).symm)

theorem intersection_moment {E X : Finset V} (inside : X⊆E) {s : ℕ} (room : s≤E.card) (r : ℕ) (small : r≤ s) :
    finite_mean (fun A : ↥(E.powersetCard s) => ((A.val∩X).card.choose r:ℝ))=
      (X.card.choose r:ℝ)*(s.choose r:ℝ)/(E.card.choose r:ℝ) := by
  classical
  rw [subset_moment X (fun A : ↥(E.powersetCard s) => A.val∩X) (fun _ => inter_subset_right) r]
  have each (T : Finset V) (h : T∈X.powersetCard r) :
      event_mean (fun A : ↥(E.powersetCard s) => T⊆A.val∩X)=(s.choose r:ℝ)/(E.card.choose r:ℝ) := by
    obtain ⟨tx,sz⟩ := mem_powersetCard.mp h
    have eq : (fun A : ↥(E.powersetCard s) => T⊆A.val∩X)=(fun A => T⊆A.val) := by
      funext A;exact propext ⟨fun h => h.trans inter_subset_left,fun h => subset_inter h tx⟩
    rw [eq,fixed_inclusion (tx.trans inside) room (sz ▸ small),sz]
  rw [sum_congr rfl each]
  simp [mul_div_assoc]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.slice_event
#print axioms Green51CrossSumProfiles.fixed_inclusion
#print axioms Green51CrossSumProfiles.intersection_moment
