import Green39QuotientAtomTails
import Green39SharpAffineHoles

/-! # Exact mass decomposition into the first two coset counts and the upper tail -/

open Finset Real Green39SharpAffineHoles Green39IndependentSliceProbability Green39SliceExtensions
open Green39FirstQuotientAtoms Green39TerminalStationaryMinimum Green39IsolatedQuotientOrders
open scoped Classical Pointwise

namespace Green39QuotientAtomPartition

theorem sum_one {q d : ℕ} [NeZero q] [NeZero (q*d)] {k : ℕ} (kp : 0 < k) (dp : 0 < d)
    (fit : k ≤ d) (gap : isolated (q*d) k d 2) :
    chance (fun A : Finset (ZMod (q*d)) => terminal k A=d) k+
      chance (fun A : Finset (ZMod (q*d)) => terminal k A=2*d) k+
      chance (fun A : Finset (ZMod (q*d)) => 2*d < terminal k A) k=1 := by
  classical
  let V := Finset (ZMod (q*d))
  let U := fun A : V => terminal k A=d
  let B := fun A : V => terminal k A=2*d
  let T := fun A : V => 2*d < terminal k A
  have dis : Disjoint (good U k) (good B k) := by
    apply disjoint_left.mpr
    intro A u b
    have e : terminal k A=d := (mem_good.mp u).2
    have h : terminal k A=2*d := (mem_good.mp b).2
    omega
  have sets : good (fun A : V => ¬T A) k=good U k ∪ good B k := by
    ext A
    simp only [mem_good,mem_union]
    constructor
    · rintro ⟨sz,h⟩
      obtain u|b := either_atom (card_pos.mp (sz ▸ kp)) dp fit gap (le_of_not_gt h)
      · exact Or.inl ⟨sz,u⟩
      · exact Or.inr ⟨sz,b⟩
    · rintro (⟨sz,u⟩|⟨sz,b⟩)
      · exact ⟨sz,by change ¬2*d < terminal k A; change terminal k A=d at u; omega⟩
      · exact ⟨sz,by change ¬2*d < terminal k A; change terminal k A=2*d at b; omega⟩
  have same : chance U k+chance B k=chance (fun A : V => ¬T A) k := by
    unfold chance
    rw [sets,card_union_of_disjoint dis,Nat.cast_add,add_div]
  have legal : d ≤ Fintype.card (ZMod (q*d)) := by
    simpa only [ZMod.card,one_mul] using Nat.mul_le_mul_right d (show 1 ≤ q from NeZero.pos q)
  change chance U k+chance B k+chance T k=1
  rw [same,add_comm]
  exact complement_chance (fit.trans legal) T

#print axioms sum_one

end Green39QuotientAtomPartition
