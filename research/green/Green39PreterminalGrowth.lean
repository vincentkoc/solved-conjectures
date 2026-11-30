import Green39PeriodicKneserInput
import Green39TerminalStationaryMinimum

/-! # Growth forced by Kneser's theorem before terminal stabilization -/

open Finset Green39FullCoverPeriods
open scoped Classical Pointwise

namespace Green39PreterminalGrowth

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def admissible (N k δ : ℕ) : Prop :=
  ∀ h q : ℕ,h∣N → 0<h → h<k → k≤h*q → δ+h≤h*q

theorem half_admissible (N k : ℕ) : admissible N k ((k+1)/2) := by
  intro h q _ hp small cap
  have two : 2≤q := by
    by_contra! low
    interval_cases q <;> simp at cap <;> omega
  have double := Nat.mul_le_mul_left h two
  omega

theorem stab_card {B : Finset G} (ne : B.Nonempty) : B.addStab.card=Nat.card (periods B) := by
  classical
  have eq : B.addStab=(periods B : Set G).toFinset := by
    ext x
    rw [mem_addStab ne,Set.mem_toFinset]
    change x+ᵥ B=B ↔ ({x}:Finset G)+B=B
    rw [show ({x}:Finset G)+B=x+ᵥ B from singleton_vadd x]
  simp [eq,Nat.card_eq_fintype_card]

theorem step (B S : Finset G) (bn : B.Nonempty) (sn : S.Nonempty) {k δ : ℕ}
    (test : k≤S.card) (gain : admissible (Fintype.card G) k δ) :
    B.card+δ≤(B+S).card ∨ k≤Nat.card (periods (B+S)) := by
  let H := periods (B+S)
  let M := (B+S).addStab
  have eq : M.card=Nat.card H := stab_card (bn.add sn)
  by_cases large : k≤Nat.card H
  · exact Or.inr large
  apply Or.inl
  have hp : 0<M.card := eq ▸ Nat.card_pos
  have mh := card_pos.mp hp
  have inc := (card_le_card_add_right (s:=B) mh)
  have sz := (card_le_card_add_right (s:=S) mh)
  have dvd : M.card∣Fintype.card G := by
    rw [eq,←Nat.card_eq_fintype_card]
    exact H.card_addSubgroup_dvd_card
  have mult : M.card∣(S+M).card :=
    @Finset.card_mulStab_dvd_card_mul_mulStab (Multiplicative G) _ _ S (B+S)
  obtain ⟨q,hq⟩ := mult
  have save := gain M.card q dvd hp (by omega) ((test.trans sz).trans_eq hq)
  have kn : (B+M).card+(S+M).card ≤ (B+S).card+M.card := add_kneser B S
  omega

#print axioms half_admissible
#print axioms stab_card
#print axioms step

end Green39PreterminalGrowth
