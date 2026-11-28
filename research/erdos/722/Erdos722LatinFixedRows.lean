import Erdos722PackedTranslationSupports

/-! # Reducing each fixed-cube count to the normalized row tables -/
namespace Erdos722.FourSymbolTranslations
open Finset LatinFillings
open scoped Classical

def fixesRows (s : List ℕ) (v : Packed) : Bool :=
  let f := decodeRows s
  let u := decodeDirection v
  decide (∀ a b c : S, f (a ^^^ u 0) (b ^^^ u 1) (c ^^^ u 2)=f a b c ^^^ u 3)

def rowCount (m : Pattern) (s : List ℕ) := ((patternSet m).filter (fun v => fixesRows s v)).card

def tableMass (m : Pattern) := ∑ s∈(pool 16).toFinset, rowCount m s

noncomputable section

private theorem concrete (s : {s // s∈(pool 16).toFinset}) (u : Word) :
    fixesRows s.val (pack u)=true ↔ ShiftFixed u (reducedRows.symm s).val := by
  rw [fixed_table_iff]
  simp only [fixesRows,decide_eq_true_eq]
  change (∀ a b c : S, decodeRows s.val (a ^^^ pack.symm (pack u) 0)
    (b ^^^ pack.symm (pack u) 1) (c ^^^ pack.symm (pack u) 2)=
    decodeRows s.val a b c ^^^ pack.symm (pack u) 3) ↔ _
  rw [Equiv.symm_apply_apply]
  rfl

private theorem from_rows (s : {s // s∈(pool 16).toFinset}) (u : Word) :
    multiplicity (mask u) (reducedRows.symm s).val=rowCount (pattern (pack u)) s.val := by
  let D := DirectionsOf (mask u)
  let q := (reducedRows.symm s).val
  let E := (patternSet (pattern (pack u))).filter (fun v => fixesRows s.val v)
  have assoc : {v : D // ShiftFixed v.val q} ≃ {v : Word // mask v=mask u ∧ ShiftFixed v q} :=
    { toFun := fun v => ⟨v.val.val,v.val.prop,v.prop⟩
      invFun := fun v => ⟨⟨v.val,v.prop.1⟩,v.prop.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have packing : {v : Word // mask v=mask u ∧ ShiftFixed v q} ≃ E := pack.subtypeEquiv fun v => by
    simp only [E,patternSet,mem_filter,mem_univ,true_and,pattern_eq_iff,concrete]
    change _ ↔ (mask (pack.symm (pack v))=mask (pack.symm (pack u))) ∧ _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  change Nat.card {v : D // ShiftFixed v.val q}=E.card
  rw [Nat.card_congr (assoc.trans packing),Nat.card_eq_fintype_card,Fintype.card_coe]

theorem normalized_mass (u : Word) :
    (∑ q : Reduced, multiplicity (mask u) q.val)=tableMass (pattern (pack u)) := by
  calc
    _=∑ s : {s // s∈(pool 16).toFinset}, multiplicity (mask u) (reducedRows.symm s).val :=
      (reducedRows.symm.sum_comp (fun q => multiplicity (mask u) q.val)).symm
    _=∑ s : {s // s∈(pool 16).toFinset}, rowCount (pattern (pack u)) s.val :=
      sum_congr rfl (fun s _ => from_rows s u)
    _=_ := sum_attach _ _

theorem fixed_from_rows (u : Word) : 3^weight (pattern (pack u))*Nat.card {q // ShiftFixed u q} =
    864*tableMass (pattern (pack u)) := by
  simpa only [direction_count,normalized_mass] using incidence_count u

#print axioms fixesRows
#print axioms rowCount
#print axioms tableMass
#print axioms normalized_mass
#print axioms fixed_from_rows
end
end Erdos722.FourSymbolTranslations
