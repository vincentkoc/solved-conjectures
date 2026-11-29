import Green33DefectOneFiniteClassification

/-! The two small examples have inverse-closed connection sets in
the cyclic groups of orders four and twelve. The classification
quantifies over all finite abelian groups. -/
namespace Green33FiniteDefectOne
open Finset
open scoped Pointwise

private theorem four_example:
    let S:Finset (ZMod 4):={1,3}
    0∉S ∧ S.card=2 ∧ (∀ x∈S,-x∈S) ∧ insert 0 S+insert 0 S=univ:=by decide +kernel

private theorem twelve_example:
    let S:Finset (ZMod 12):={2,3,9,10}
    0∉S ∧ S.card=4 ∧ (∀ x∈S,-x∈S) ∧ insert 0 S+insert 0 S=univ:=by decide +kernel

/-- Existence of an undirected abelian Cayley graph of degree 2m
at the specified order and diameter at most two. For positive m,
the order exceeds 2m+1, so its diameter is exactly two. -/
def Realized (m:ℕ):Prop:=∃ (G:Type) (_:AddCommGroup G) (_:Fintype G) (_:DecidableEq G),
  Fintype.card G=2*m*(m+1) ∧ ∃ S:Finset G,0∉S ∧ S.card=2*m ∧
    (∀ x∈S,-x∈S) ∧ insert 0 S+insert 0 S=univ

theorem defect_one_classification (m:ℕ) (pos:0< m):Realized m ↔ m=1 ∨ m=2:=by
  constructor
  · rintro ⟨G,_,_,_,ord,S,_,size,_,full⟩
    by_contra! bad
    exact cayley_exclusion m (by omega) ord S size.le full
  rintro (rfl|rfl)
  · exact ⟨ZMod 4,inferInstance,inferInstance,inferInstance,by rw [ZMod.card],_,four_example⟩
  exact ⟨ZMod 12,inferInstance,inferInstance,inferInstance,by rw [ZMod.card],_,twelve_example⟩

#print axioms defect_one_classification
end Green33FiniteDefectOne
