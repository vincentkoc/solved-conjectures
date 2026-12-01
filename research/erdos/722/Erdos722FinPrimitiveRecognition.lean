import Erdos722BinaryPrimitiveCircleFamily
import Erdos722LabelledCircleRecognition

/-! A concrete small recognition family on the literal Fin point sets
and with the Steiner predicate in the pinned conjecture. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint SublinePencils
open scoped Classical

theorem fin_primitive_circle_tests {d n : ℕ} (degree : 2≤d) (pos : 0<n) (dv : d∣n) :
    let q := 2^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (2^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ ∃ T⊆D,T.card=2*q+4 ∧
        ∀ u : Fin (q^2+1) ↪ Fin (2^n+1),(∀ B∈T,B.map u∈C) ↔ ∀ B∈D,B.map u∈C := by
  classical
  let K := GaloisField 2 (2*d)
  let L := GaloisField 2 n
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  let q := 2^d
  have sk : Fintype.card K=2^(2*d) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  have sl : Fintype.card L=2^n := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ pos.ne'
  have sq : Fintype.card K=q^2 := by rw [sk,mul_comm,pow_mul]
  let l := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sq))).symm
  let m := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sl))).symm
  obtain ⟨E,F,se,sf,_,_,_,law⟩ := binary_primitive_circle_family degree dv sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have de := Sublines.blocks_isBlockDesign E.subtype l
  have df := Sublines.blocks_isBlockDesign F.subtype m
  have ec : Fintype.card E=q := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=q := by simpa only [Nat.card_eq_fintype_card] using sf
  rw [ec] at de
  rw [fc] at df
  obtain ⟨count,U,sub,_,all⟩ := law ∞
  have large : 2<q := lt_of_lt_of_le (by decide : 2<2^2) (Nat.pow_le_pow_right (by decide) degree)
  have existsA : 0<q^2*(q-1) := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨A,ha⟩ := Finset.card_pos.mp (count ▸ existsA)
  obtain ⟨size,test,_,_⟩ := all A ha
  have source : insert A U⊆design E := by
    intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact (mem_filter.mp ha).1
    · exact (mem_filter.mp (sub hb)).1
  obtain ⟨T,Ts,hT,tr⟩ := label_circle_tests E F l m _ source test
  exact ⟨_,_,de,df,T,Ts,hT.trans size,tr⟩

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.fin_primitive_circle_tests
