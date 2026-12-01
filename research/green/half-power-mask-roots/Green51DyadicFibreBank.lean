import Green51VisibleLineObstructions

/-! # Counting omissions visible from each line in a class -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51SharedLines

variable {Q V : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q] [DecidableEq V]

def mass (D : Finset (Q × V)) (i : Q) : ℕ := (D.filter fun d => d.1=i).card

theorem shifted_mass (two : ∀ x : Q,x+x=0) (D : Finset (Q × V)) (S : Finset Q) (j : Q) :
    ∑ i ∈ S,mass D (j+i) = (D.filter fun d => j+d.1 ∈ S).card := by
  rw [←sum_card_fiberwise_eq_card_filter D S (fun d => j+d.1)]
  apply sum_congr rfl
  intro i _
  unfold mass
  apply congrArg Finset.card
  apply filter_congr
  intro d _
  constructor
  · intro eq;rw [eq,←add_assoc,two,zero_add]
  · intro eq;rw [←eq,←add_assoc,two,zero_add]

theorem visible_mass (two : ∀ x : Q,x+x=0) (D : Finset (Q × V)) (zero : ∀ d ∈ D,d.1≠0)
    {S : Finset Q} {j : Q} (hj : j ∈ S) {h : ℕ} (bound : ∀ i ∈ S,mass D i ≤ h) :
    (visible D S j).card ≤ h+∑ i ∈ S.erase j,(h+mass D (j+i)) := by
  classical
  have zero_mass : mass D (j+j)=0 := by
    rw [two];simp only [mass,card_eq_zero,filter_eq_empty_iff];exact zero
  let L := D.filter fun d => d.1 ∈ S
  let R := D.filter fun d => j+d.1 ∈ S
  have sub : visible D S j ⊆ L ∪ R := by
    intro d hd
    rcases mem_filter.mp hd with ⟨inD,low|high⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨inD,low⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨inD,high⟩)
  have left : L.card = (∑ i ∈ S.erase j,mass D i)+mass D j :=
    (sum_card_fiberwise_eq_card_filter D S Prod.fst).symm.trans (sum_erase_add _ _ hj).symm
  have right : R.card = ∑ i ∈ S.erase j,mass D (j+i) := by
    rw [←shifted_mass two D S j,←sum_erase_add _ _ hj,zero_mass,add_zero]
  calc
    _ ≤ L.card+R.card := (card_le_card sub).trans (card_union_le _ _)
    _ ≤ ((∑ _i ∈ S.erase j,h)+h)+(∑ i ∈ S.erase j,mass D (j+i)) := by
      rw [left,right]
      exact Nat.add_le_add_right (Nat.add_le_add
        (sum_le_sum (fun i hi => bound i (mem_of_mem_erase hi))) (bound _ hj)) _
    _ = _ := by rw [sum_add_distrib];omega

end Green51SharedLines

#print axioms Green51SharedLines.shifted_mass
#print axioms Green51SharedLines.visible_mass
