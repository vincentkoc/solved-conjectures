import Erdos722ReducedLatinRows

/-! # Counting labelled Latin squares on four symbols by their four rows -/
namespace Erdos722.FourSymbolSquares
open Erdos722.LatinFillings Equiv
abbrev S := Fin 4
abbrev Table := S → S → S

def IsSquare (u : Table) : Prop :=
  (∀ i, Function.Injective (u i)) ∧ (∀ j, Function.Injective (fun i => u i j))

abbrev Square := {u : Table // IsSquare u}

abbrev Normal := {u : Square // ∀ j, u.val 0 j=j}

private noncomputable def firstRow (u : Square) : Perm S := Equiv.ofBijective (u.val 0)
  ⟨u.prop.1 0,Finite.surjective_of_injective (u.prop.1 0)⟩

private def act (f : Perm S) (u : Square) : Square :=
  ⟨fun i j => f (u.val i j),fun i => f.injective.comp (u.prop.1 i),
    fun j => f.injective.comp (u.prop.2 j)⟩

/-- Normalizing the first row leaves a free choice of the output labels. -/
noncomputable def first_row_equiv : Square ≃ Perm S × Normal where
  toFun u := (firstRow u,⟨act (firstRow u).symm u,fun j => (firstRow u).symm_apply_apply j⟩)
  invFun v := act v.1 v.2.val
  left_inv u := by
    apply Subtype.ext
    funext i j
    exact (firstRow u).apply_symm_apply _
  right_inv v := by
    obtain ⟨f,u⟩ := v
    have eq : firstRow (act f u.val)=f := by
      apply Equiv.ext
      intro j
      change f (u.val.val 0 j)=f j
      rw [u.prop]
    apply Prod.ext eq
    apply Subtype.ext
    apply Subtype.ext
    funext i j
    change (firstRow (act f u.val)).symm (f (u.val.val i j))=u.val.val i j
    rw [eq,Equiv.symm_apply_apply]

private abbrev Rows := ℕ × ℕ × ℕ × ℕ

private def codes : List Rows := [228].flatMap fun a =>
  (latinRows.filter (apart a)).flatMap fun b =>
  (latinRows.filter fun c => apart a c && apart b c).flatMap fun c =>
  (latinRows.filter fun d => apart a d && apart b d && apart c d).map fun d => (a,b,c,d)

private def row (r : Rows) : S → ℕ := ![r.1,r.2.1,r.2.2.1,r.2.2.2]

private def encode (f : Table) : Rows := (rowCode (f 0),rowCode (f 1),rowCode (f 2),rowCode (f 3))
private def decode (r : Rows) : Table := fun i j => entry (row r i) j

private theorem decoding (f : Table) : decode (encode f)=f := by
  funext i j
  fin_cases i <;> apply entry_code

private theorem included (u : Normal) : encode u.val.val∈codes := by
  let f := u.val.val
  have first : rowCode (f 0)=228 := by rw [show f 0=id from funext u.prop]; decide
  have mem (i : S) := code_mem (u.val.prop.1 i)
  have dis {i j : S} (h : i≠j) : apart (rowCode (f i)) (rowCode (f j))=true := by
    apply (apart_iff _ (mem i) _ (mem j)).mpr
    intro k
    simpa only [entry_code] using (u.val.prop.2 k).ne h
  unfold codes
  simp only [List.mem_flatMap,List.mem_filter,List.mem_map,Bool.and_eq_true]
  exact ⟨_,by simpa only [List.mem_singleton] using first,_,⟨mem 1,dis (i:=0) (j:=1) (by decide)⟩,_,
    ⟨mem 2,dis (i:=0) (j:=2) (by decide),dis (i:=1) (j:=2) (by decide)⟩,_,
    ⟨mem 3,⟨dis (i:=0) (j:=3) (by decide),dis (i:=1) (j:=3) (by decide)⟩,
      dis (i:=2) (j:=3) (by decide)⟩,rfl⟩

private instance (u : Table) : Decidable (IsSquare u) := by
  unfold IsSquare Function.Injective
  infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem census : codes.length=24 ∧ codes.Nodup ∧
    ∀ r∈codes, IsSquare (decode r) ∧ (∀ j, decode r 0 j=j) ∧ encode (decode r)=r := by decide +kernel

private def codeEquiv : Normal ≃ {r // r∈codes.toFinset} where
  toFun u := ⟨encode u.val.val,List.mem_toFinset.mpr (included u)⟩
  invFun r := ⟨⟨decode r.val,(census.2.2 _ (List.mem_toFinset.mp r.prop)).1⟩,
    (census.2.2 _ (List.mem_toFinset.mp r.prop)).2.1⟩
  left_inv _ := Subtype.ext (Subtype.ext (decoding _))
  right_inv r := Subtype.ext (census.2.2 _ (List.mem_toFinset.mp r.prop)).2.2

/-- All rows, columns and symbols have fixed labels. -/
theorem square_count : Nat.card Square=576 := by
  have norm : Nat.card Normal=24 := by
    rw [Nat.card_congr codeEquiv,Nat.card_eq_fintype_card,Fintype.card_coe,
      List.toFinset_card_of_nodup census.2.1,census.1]
  rw [Nat.card_congr first_row_equiv,Nat.card_prod,norm,Nat.card_eq_fintype_card,Fintype.card_perm]
  decide

#print axioms S
#print axioms Table
#print axioms IsSquare
#print axioms Square
#print axioms Normal
#print axioms first_row_equiv
#print axioms square_count
end Erdos722.FourSymbolSquares
