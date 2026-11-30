import Green39TerminalStationaryMinimum
import Green39PeriodicCoverQuotients

/-! # Exact terminal expansion as a minimum of quotient covering costs -/

open Finset Green39FullCoverPeriods Green39ExpansionQuotients Green39ListExpansionMinimum
open Green39PeriodicCoverQuotients Green39TerminalStationaryMinimum
open scoped Classical Pointwise

namespace Green39TerminalQuotientCost

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def quotientCost (A : Finset G) (H : AddSubgroup G) : ℕ :=
  Nat.card H*minimum 0 0 (A.image (QuotientAddGroup.mk' H))

private theorem cover_minimum {A : Finset G} (ne : A.Nonempty) :
    ∃ W : Finset G,A+W=univ ∧ W.card ≤ minimum 0 0 A := by
  obtain ⟨W,Ss,cov,len,_,sz⟩ := Green39ListExpansionMinimum.witness (h:=0) ne (Nat.zero_le _)
  have eq : Ss=[] := List.length_eq_zero_iff.mp len
  exact ⟨W,cov,by simpa [eq] using sz⟩

theorem upper {A : Finset G} (ne : A.Nonempty) (H : AddSubgroup G) {k : ℕ} (large : k≤Nat.card H) :
    terminal k A ≤ quotientCost A H := by
  let C := A.image (QuotientAddGroup.mk' H)
  obtain ⟨W,cov,sz⟩ := cover_minimum (show C.Nonempty from ne.image _)
  apply le_of_stationary
  refine ⟨lift H W,(lift_cover H A W).mpr cov,?_,?_⟩
  · exact large.trans (Nat.card_le_card_of_injective (AddSubgroup.inclusion (periods_lift H W))
      (AddSubgroup.inclusion_injective _))
  · rw [lift_card]
    exact Nat.mul_le_mul_left _ sz

theorem attained {A : Finset G} (ne : A.Nonempty) {k : ℕ} (fit : k≤Fintype.card G) :
    ∃ H : AddSubgroup G,k≤Nat.card H ∧ terminal k A=quotientCost A H := by
  obtain ⟨B,cov,large,sz⟩ := Green39TerminalStationaryMinimum.witness ne fit
  let H := periods B
  let W := B.image (QuotientAddGroup.mk' H)
  have saturated : lift H W=B := lift_image B H le_rfl
  have projected : A.image (QuotientAddGroup.mk' H)+W=univ := (lift_cover H A W).mp (by rwa [saturated])
  have minC : minimum 0 0 (A.image (QuotientAddGroup.mk' H)) ≤ W.card :=
    le_of_feasible ⟨W,[],projected,rfl,by simp,by simp⟩
  refine ⟨H,large,le_antisymm (upper ne H large) ?_⟩
  calc
    quotientCost A H ≤ Nat.card H*W.card := Nat.mul_le_mul_left _ minC
    _ = B.card := (lift_card H W).symm.trans (congrArg Finset.card saturated)
    _ ≤ _ := sz

theorem eventual_value {A : Finset G} (ne : A.Nonempty) {k : ℕ} (kp : 0<k) (fit : k≤Fintype.card G) :
    ∃ H : AddSubgroup G,k≤Nat.card H ∧
      (∀ J : AddSubgroup G,k≤Nat.card J → quotientCost A H≤quotientCost A J) ∧
      ∀ r : ℕ,quotientCost A H-minimum k 0 A≤r → minimum k r A=quotientCost A H := by
  obtain ⟨H,large,eq⟩ := attained ne fit
  refine ⟨H,large,fun J fit' => eq ▸ upper ne J fit',?_⟩
  intro r enough
  rw [←eq] at enough ⊢
  exact stabilized kp ne fit enough

#print axioms upper
#print axioms attained
#print axioms eventual_value

end Green39TerminalQuotientCost
