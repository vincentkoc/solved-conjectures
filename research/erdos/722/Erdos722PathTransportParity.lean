import Erdos722RigidPathMatching

/-! # Odd transports in the rigid four-point matching -/

namespace Erdos722.PathTransport
open Equiv Finset FourPoint
open scoped Classical

/-- Among permutations of the three directions these are the transpositions. -/
def oddColour (s : Colour) : Bool := decide (s≠1 ∧ s*s=1)

private theorem odd_square : ∀ a b x y : Colour, b*x=y*a →
    (oddColour a=oddColour b ↔ oddColour x=oddColour y) := by decide +kernel

theorem odd_path (i j : ℕ) : oddColour (pathColour i j)=true ↔
    2 ≤ i ∧ 2 ≤ j ∧ (i+1=j ∨ j+1=i) := by
  rw [← pathTag_two]
  have vals : oddColour 1=false ∧ oddColour pathSwap=true ∧
      oddColour threeCycle=false ∧ oddColour threeCycle⁻¹=false := by decide +kernel
  unfold pathColour
  by_cases one : pathTag i j=1
  · simp [one,vals.1]
  by_cases two : pathTag i j=2
  · simp [two,vals.2.1]
  · by_cases lt : i<j <;> simp [one,two,lt,vals.2.2.1,vals.2.2.2]

/-- The odd edges at a point have at most two possible endpoints, in any labelling. -/
theorem odd_degree {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (e : I ≃ Fin n) (i : I) :
    (univ.filter fun j => oddColour (pathColour (e i).val (e j).val)=true).card ≤ 2 := by
  let a := (e i).val
  let T : Finset ℕ := {a-1,a+1}
  have h := card_le_card_of_injOn (fun j : I => (e j).val) (t:=T)
    (s:=univ.filter fun j => oddColour (pathColour (e i).val (e j).val)=true) (by
      intro j hj
      obtain ⟨_,_,adj⟩ := (odd_path ..).mp (mem_filter.mp hj).2
      change (e j).val∈({(e i).val-1,(e i).val+1} : Finset ℕ)
      rw [mem_insert,mem_singleton]
      omega) (Fin.val_injective.comp e.injective).injOn
  exact h.trans card_le_two

/-- In a change of coordinates preserving all pair transports, the local colour
permutations have common parity, even when the base permutation moves the root. -/
theorem common_parity {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (e : I ≃ Fin n) (hn : 7≤n) (b : Perm I) (s : I → Colour)
    (law : ∀ i j, s j*pathColour (e i).val (e j).val=
      pathColour (e (b i)).val (e (b j)).val*s i) : ∀ i j, oddColour (s i)=oddColour (s j) := by
  let o : I := e.symm ⟨0,by omega⟩
  have root (i : I) : pathColour (e o).val (e i).val=1 := by
    simp [o,pathColour,pathTag]
  have even : oddColour 1=false := by decide
  have each (i : I) : oddColour (s i)=oddColour (s o) := by
    let B (f : I ≃ Fin n) (v : I) := univ.filter fun j => oddColour (pathColour (f v).val (f j).val)=true
    let g := b.trans e
    let U := B g o ∪ B e i ∪ B g i
    have size : U.card≤6 := by
      have h1 := card_union_le (B g o) (B e i)
      have h2 := card_union_le (B g o ∪ B e i) (B g i)
      have x := odd_degree g o
      have y := odd_degree e i
      have z := odd_degree g i
      change (B g o).card≤2 at x
      change (B e i).card≤2 at y
      change (B g i).card≤2 at z
      change (B g o ∪ B e i ∪ B g i).card≤6
      omega
    have lt : U.card < (univ : Finset I).card := by
      rw [card_univ,Fintype.card_congr e,Fintype.card_fin];omega
    obtain ⟨k,_,hk⟩ := exists_mem_notMem_of_card_lt_card lt
    have outside : k∉B g o ∧ k∉B e i ∧ k∉B g i := by simpa [U,or_assoc] using hk
    have zero (f : I ≃ Fin n) (v : I) (h : k∉B f v) :
        oddColour (pathColour (f v).val (f k).val)=false := by simpa [B] using h
    have left := (odd_square _ _ _ _ (law i k)).mpr ((zero e i outside.2.1).trans (zero g i outside.2.2).symm)
    have right := (odd_square _ _ _ _ (law o k)).mpr ((root k ▸ even).trans (zero g o outside.1).symm)
    exact left.trans right.symm
  exact fun i j => (each i).trans (each j).symm

theorem edge_parity {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (e : I ≃ Fin n) (hn : 7≤n) (b : Perm I) (s : I → Colour)
    (law : ∀ i j, s j*pathColour (e i).val (e j).val=
      pathColour (e (b i)).val (e (b j)).val*s i) (i j : I) :
    oddColour (pathColour (e i).val (e j).val)=oddColour (pathColour (e (b i)).val (e (b j)).val) :=
  (odd_square _ _ _ _ (law i j)).mp (common_parity e hn b s law i j)

#print axioms edge_parity
#print axioms oddColour
#print axioms odd_path
#print axioms odd_degree
#print axioms common_parity
end Erdos722.PathTransport
