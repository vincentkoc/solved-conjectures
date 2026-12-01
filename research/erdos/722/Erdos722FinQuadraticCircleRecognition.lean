import Erdos722PrescribedQuadraticCircleRecognition
import Erdos722QuadraticPlaneScalarOrders
import Erdos722LabelledCircleRecognition

/-! A concrete small recognition family on the literal Fin point sets
and with the Steiner predicate in the pinned conjecture. -/
namespace Erdos722.QuadraticCircleRigidity
open ScalarGraphTests ErasedDirections Finset OnePoint SublinePencils
open scoped Classical

theorem fin_quadratic_circle_tests (p : ℕ) [Fact p.Prime] {d n : ℕ} (degree : 0<d) (pos : 0<n) (dv : d∣n) (large : 2<p^d) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ ∃ T⊆D,T.card=2*q+4 ∧
        ∀ u : Fin (q^2+1) ↪ Fin (p^n+1),(∀ B∈T,B.map u∈C) ↔ ∀ B∈D,B.map u∈C := by
  classical
  let K := GaloisField p (2*d)
  let L := GaloisField p n
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  let q := p^d
  have sk : Fintype.card K=p^(2*d) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p _ (by omega)
  have sl : Fintype.card L=p^n := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p _ pos.ne'
  have sq : Fintype.card K=q^2 := by rw [sk,mul_comm,pow_mul]
  let l := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sq))).symm
  let m := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sl))).symm
  obtain ⟨E,se⟩ := scalar_at_degree p degree (dvd_mul_left d 2) sk
  obtain ⟨F,sf⟩ := scalar_at_degree p degree dv sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have de := Sublines.blocks_isBlockDesign E.subtype l
  have df := Sublines.blocks_isBlockDesign F.subtype m
  have ec : Fintype.card E=q := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=q := by simpa only [Nat.card_eq_fintype_card] using sf
  rw [ec] at de
  rw [fc] at df
  obtain ⟨_,_,count,U,sub,_,_,_,all⟩ := prescribed_circle_tests.{0} E q ec large sq ∞
  have existsA : 0<q^2*(q-1) := Nat.mul_pos (by positivity) (by omega)
  obtain ⟨A,ha⟩ := Finset.card_pos.mp (count ▸ existsA)
  obtain ⟨size,_,tests⟩ := all A ha
  have test := (tests F).1
  have source : insert A U⊆design E := by
    intro B hb
    rcases mem_insert.mp hb with rfl|hb
    · exact (mem_filter.mp ha).1
    · exact (mem_filter.mp (sub hb)).1
  obtain ⟨T,Ts,hT,tr⟩ := label_circle_tests E F l m _ source test
  exact ⟨_,_,de,df,T,Ts,hT.trans size,tr⟩

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.fin_quadratic_circle_tests
