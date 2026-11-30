import Green39TerminalQuotientCost

/-! # The attainable cardinalities of periodic covers as integers -/

open Finset Green39ExpansionQuotients Green39FullCoverPeriods Green39TerminalStationaryMinimum
open Green39PeriodicCoverQuotients
open scoped Classical Pointwise

namespace Green39PeriodicCoverSizes

def eligible (N k m : ℕ) : Prop := m ≤ N ∧ ∃ d : ℕ,d ∣ N ∧ k ≤ d ∧ d ∣ m

noncomputable def ceiling (N k L : ℕ) : ℕ :=
  if ex : ∃ m,L ≤ m ∧ eligible N k m then Nat.find ex else N

theorem spec {N k L : ℕ} (fit : k ≤ N) (room : L ≤ N) :
    L ≤ ceiling N k L ∧ eligible N k (ceiling N k L) := by
  have ex : ∃ m,L ≤ m ∧ eligible N k m := ⟨N,room,le_rfl,N,dvd_refl _,fit,dvd_refl _⟩
  simpa only [ceiling,dif_pos ex] using Nat.find_spec ex

theorem minimal {N k L m : ℕ} (budget : L ≤ m) (ok : eligible N k m) : ceiling N k L ≤ m := by
  have ex : ∃ n,L ≤ n ∧ eligible N k n := ⟨m,budget,ok⟩
  simpa only [ceiling,dif_pos ex] using Nat.find_min' ex ⟨budget,ok⟩

theorem multiple_le {d m n L : ℕ} (dm : d ∣ m) (dn : d ∣ n) (short : m < L+d) (room : L ≤ n) : m ≤ n := by
  obtain ⟨i,rfl⟩ := dm
  obtain ⟨j,rfl⟩ := dn
  by_contra! no
  have lt : j < i := by
    by_contra! out
    exact (not_le_of_gt no) (Nat.mul_le_mul_left _ out)
  have inc := Nat.mul_le_mul_left d (show j+1 ≤ i by omega)
  rw [Nat.mul_add,Nat.mul_one] at inc
  omega

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem period_dvd (B : Finset G) (H : AddSubgroup G) (per : H ≤ periods B) : Nat.card H ∣ B.card := by
  refine ⟨(B.image (QuotientAddGroup.mk' H)).card,?_⟩
  exact (congrArg Finset.card (lift_image B H per)).symm.trans (lift_card H _)

theorem terminal_eligible {A : Finset G} {k : ℕ} (ne : A.Nonempty) (fit : k ≤ Fintype.card G) :
    eligible (Fintype.card G) k (terminal k A) := by
  obtain ⟨B,full,per,sz⟩ := witness ne fit
  have eq := le_antisymm sz (le_of_stationary (show stationary k B.card A from ⟨B,full,per,le_rfl⟩))
  rw [←eq]
  exact ⟨card_le_univ _,Nat.card (periods B),by simpa [Nat.card_eq_fintype_card] using (periods B).card_addSubgroup_dvd_card,
    per,period_dvd B _ le_rfl⟩

#print axioms spec
#print axioms minimal
#print axioms multiple_le
#print axioms period_dvd
#print axioms terminal_eligible

end Green39PeriodicCoverSizes
