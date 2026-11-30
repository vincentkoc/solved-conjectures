import Erdos722SubfieldOrderRigidity

/-! A subfield of prescribed finite order is unique inside the ambient field.
Consequently the complete collection of induced sublines of that order is a
single projective orbit. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset Polynomial HoleGeometry
variable {K F : Type*} [Field K] [DecidableEq K] [Field F]
noncomputable section

omit [DecidableEq K] in
theorem subfield_roots (S : Subfield K) [Fintype S] (x : K) :
    x∈S ↔ x∈(X^(Nat.card S)-X : K[X]).roots := by
  classical
  let q := Fintype.card S
  let P : S[X] := X^q-X
  have roots : P.roots=univ.val := FiniteField.roots_X_pow_card_sub_X S
  have degree : P.roots.card=P.natDegree := by
    rw [roots,←Finset.card_def,card_univ,FiniteField.X_pow_card_sub_X_natDegree_eq S Fintype.one_lt_card]
  have eq := Polynomial.roots_map_of_injective_of_card_eq_natDegree (f:=S.subtype) S.subtype.injective degree
  rw [roots] at eq
  have mapped : P.map S.subtype = X^(Nat.card S)-X := by simp [P,q,Nat.card_eq_fintype_card]
  rw [mapped] at eq
  rw [←eq,Multiset.mem_map]
  constructor
  · exact fun h ↦ ⟨⟨x,h⟩,Finset.mem_univ _,rfl⟩
  · rintro ⟨y,_,rfl⟩
    exact y.property

omit [DecidableEq K] in
theorem subfields_same_card (S L : Subfield K) [Fintype S] [Fintype L] (h : Nat.card S=Nat.card L) :
    S=L := by
  ext x
  rw [subfield_roots S,subfield_roots L,h]

theorem supports_of_order [Fintype F] [Fintype K] (f : F →+* K) (U : Finset (OnePoint K)) :
    U∈Sublines.blocks f (Equiv.refl _) ↔ isSubfieldLine U ∧ U.card=Nat.card F+1 := by
  classical
  simp only [Sublines.blocks,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨⟨f.fieldRange,g,subline_support f g⟩,embedded_size f g⟩
  · rintro ⟨⟨S,g,mem⟩,size⟩
    let : Fintype S := Fintype.ofFinite S
    let : Fintype f.fieldRange := Fintype.ofFinite f.fieldRange
    have cardS : Nat.card S=Nat.card F := by rwa [subfield_support_eq S g mem,embedded_size,Nat.add_right_cancel_iff] at size
    have same := subfields_same_card S f.fieldRange (cardS.trans (Nat.card_congr f.rangeRestrictFieldEquiv.toEquiv))
    refine ⟨g,?_⟩
    ext p
    obtain ⟨x,hx⟩ := (MulAction.toPerm g).surjective p
    change g • x=p at hx
    subst p
    rw [mem,subline_support,same]

#print axioms subfield_roots
#print axioms subfields_same_card
#print axioms supports_of_order
end
end Erdos722.TwoPunctures
