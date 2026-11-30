import Green39ProgressionGapEstimate

/-! # Counting the exceptional pairs of directions in the prime cyclic group -/

open Finset Green39DirectionIntersections Green39ProgressionWindowGeometry
open scoped Pointwise Classical

namespace Green39ExceptionalWindowPairs

variable {p : ℕ} [Fact p.Prime]

def directions (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0

def bad (d : ZMod p) (m H : ℕ) : Finset (ZMod p) :=
  (directions p).filter (fun e => H≤overlap (differences p m) (e/d) ∨
    H≤overlap (differences p m) (d/e))

theorem bound (d : ZMod p) (dn : d≠0) (m H : ℕ) : (bad d m H).card*H ≤ 2*(2*m+1)^2 := by
  let S := differences p m
  let Q := (directions p).filter (fun r => H≤overlap S r)
  let forward := (directions p).filter (fun e => H≤overlap S (e/d))
  let backward := (directions p).filter (fun e => H≤overlap S (d/e))
  have left : forward.card ≤ Q.card := by
    apply card_le_card_of_injOn (fun e => e/d)
    · intro e he
      obtain ⟨ne,hit⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨div_ne_zero (mem_erase.mp ne).1 dn,mem_univ _⟩,hit⟩
    · intro a _ b _ eq;exact (div_left_inj' dn).mp eq
  have right : backward.card ≤ Q.card := by
    apply card_le_card_of_injOn (fun e => d/e)
    · intro e he
      obtain ⟨ne,hit⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨div_ne_zero dn (mem_erase.mp ne).1,mem_univ _⟩,hit⟩
    · intro a _ b _ eq
      have h := congrArg (fun u : ZMod p => d/u) eq
      simpa [div_div_eq_mul_div,dn] using h
  have sub : bad d m H ⊆ forward∪backward := by
    intro e he
    obtain ⟨ne,h|h⟩ := mem_filter.mp he
    · exact mem_union_left _ (mem_filter.mpr ⟨ne,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨ne,h⟩)
  have cnt := (card_le_card sub).trans ((card_union_le ..).trans (add_le_add left right))
  have away : 0∉S := notMem_erase _ _
  have mass := exceptional S away H
  change Q.card*H≤S.card^2 at mass
  have sz : S.card^2≤(2*m+1)^2 := Nat.pow_le_pow_left (differences_bound ..) 2
  have double := Nat.mul_le_mul_right H cnt
  rw [Nat.add_mul] at double;omega

theorem pair {d e : ZMod p} {m H : ℕ} (en : e≠0) (ok : e∉bad d m H) :
    ∀ a∈({d,e}: Finset (ZMod p)), ∀ b∈({d,e}:Finset (ZMod p)),
      a≠b → 1+overlap (differences p m) (b/a) ≤ H := by
  have h : ¬(H≤overlap (differences p m) (e/d) ∨ H≤overlap (differences p m) (d/e)) := by
    intro h
    exact ok (mem_filter.mpr ⟨mem_erase.mpr ⟨en,mem_univ _⟩,h⟩)
  intro a ha b hb ab
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | contradiction | omega

#print axioms bound
#print axioms pair

end Green39ExceptionalWindowPairs
