import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! # A short positive return in any nonempty set of cyclic positions -/
namespace Erdos478.SpacedPhases
open Finset
noncomputable section

/-- Packing disjoint clockwise arcs also counts a return from a single point to itself. -/
theorem cyclic_arc_packing {m L : ℕ} (hm : 0<m) (S : Finset ℕ) (sub : S⊆range m)
    (avoid : ∀ a∈S,∀ j,0<j → j≤L → (a+j)%m∉S) :
    S.card*(L+1)≤m := by
  let put (x : ℕ × ℕ) := (x.1+x.2)%m
  have cancel {a b i j : ℕ} (hb : b<m) (eq : (a+i)%m=(b+j)%m) (hle : j ≤ i) :
      (a+(i-j))%m=b := by
    have e : (a+(i-j))+j ≡ b+j [MOD m] := by
      have id : a+(i-j)+j=a+i := by omega
      rw [id]
      exact eq
    have same : (a+(i-j))%m=b%m := Nat.ModEq.add_right_cancel' j e
    simpa only [Nat.mod_eq_of_lt hb] using same
  have inj : Set.InjOn put (S ×ˢ range (L+1) : Finset (ℕ × ℕ)) := by
    rintro ⟨a,i⟩ hx ⟨b,j⟩ hy eq
    obtain ⟨ha,hi⟩ := mem_product.mp hx
    obtain ⟨hb,hj⟩ := mem_product.mp hy
    have boundI := mem_range.mp hi
    have boundJ := mem_range.mp hj
    change (a+i)%m=(b+j)%m at eq
    rcases lt_trichotomy i j with lt|same|gt
    · have e := cancel (mem_range.mp (sub ha)) eq.symm lt.le
      exact False.elim (avoid b hb (j-i) (by omega) (by omega) (by rw [e];exact ha))
    · subst j
      have e := cancel (mem_range.mp (sub hb)) eq (le_refl _)
      simp only [Nat.sub_self,Nat.add_zero,Nat.mod_eq_of_lt (mem_range.mp (sub ha))] at e
      exact Prod.ext e rfl
    · have e := cancel (mem_range.mp (sub hb)) eq gt.le
      exact False.elim (avoid a ha (i-j) (by omega) (by omega) (by rw [e];exact hb))
  have maps (x : ℕ × ℕ) (_ : x∈S ×ˢ range (L+1)) : put x∈range m :=
    mem_range.mpr (Nat.mod_lt _ hm)
  simpa only [card_product,card_range] using card_le_card_of_injOn put maps inj

/-- At least one pair of successive observations has positive distance at most the mean spacing. -/
theorem short_return {m : ℕ} (hm : 0<m) (S : Finset ℕ) (sub : S⊆range m) (hne : S.Nonempty) :
    ∃ a∈S,∃ l,0<l ∧ l≤m ∧ l*S.card≤m ∧ (a+l)%m∈S := by
  have pos := card_pos.mpr hne
  by_contra! none
  have avoid (a : ℕ) (ha : a∈S) (j : ℕ) (hj : 0<j) (small : j≤m/S.card) :
      (a+j)%m∉S :=
    none a ha j hj (small.trans (Nat.div_le_self ..)) ((Nat.le_div_iff_mul_le pos).mp small)
  have bound := cyclic_arc_packing hm S sub avoid
  have bad := Nat.lt_mul_div_succ m pos
  omega

#print axioms cyclic_arc_packing
#print axioms short_return
end
end Erdos478.SpacedPhases
