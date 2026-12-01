import Erdos722LabelledCircleDistanceRows
import Erdos722FinQuadraticCircleRecognition

/-! Quadratic source circle planes and every compatible extension target
admit the same fully explicit arithmetic agreement-row description. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint CircleInterpolation SublinePencils QuadraticCircleRigidity
open scoped Classical

theorem quadratic_labelled_rows (p : ℕ) [Fact p.Prime] {d n : ℕ} (pd : 0<d) (pn : 0<n)
    (dv : 2*d∣n) (large : 2<p^d) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ realizesRow D C (agreementTable p (2*d) (p^n+1) (2*d)) := by
  classical
  let K := GaloisField p (2*d)
  let L := GaloisField p n
  let : Fintype K := Fintype.ofFinite _
  let : Fintype L := Fintype.ofFinite _
  have sk : Fintype.card K=p^(2*d) := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ (by omega)
  have sl : Fintype.card L=p^n := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ pn.ne'
  have sq : Fintype.card K=(p^d)^2 := sk.trans (by rw [mul_comm,pow_mul])
  let l := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sq))).symm
  let m := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sl))).symm
  obtain ⟨E,se⟩ := scalar_at_degree p pd (dvd_mul_left d 2) sk
  obtain ⟨F,sf⟩ := scalar_at_degree p pd ((dvd_mul_left d 2).trans dv) sl
  let : Fintype E := Fintype.ofFinite _
  let : Fintype F := Fintype.ofFinite _
  have ec : Fintype.card E=p^d := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=p^d := by simpa only [Nat.card_eq_fintype_card] using sf
  have ep : E≠⊤ := by
    intro eq
    have same := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [←eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ec,sq] at same
    nlinarith
  have ds := Sublines.blocks_isBlockDesign E.subtype l
  have cs := Sublines.blocks_isBlockDesign F.subtype m
  rw [ec] at ds
  rw [fc] at cs
  exact ⟨_,_,ds,cs,labelled_degree_table E F ep (ec ▸ large) (se.trans sf.symm) l m p sk sl (by omega) dv⟩

theorem order_ten_to_eighty_two :
    ∃ (D : Finset (Finset (Fin 10))) (C : Finset (Finset (Fin 82))),
      D.IsBlockDesign 3 4 ∧ C.IsBlockDesign 3 4 ∧ realizesRow D C
        (fun j ↦ if j=0 then 940194 else if j=1 then 115520 else if j=2 then 6975 else
          if j=4 then 30 else if j=10 then 1 else 0) := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨D,C,d,c,row⟩ := quadratic_labelled_rows 3 (d:=1) (n:=4) (by decide) (by decide) (by decide) (by decide)
  refine ⟨D,C,d,c,?_⟩
  refine Eq.mpr (congrArg (realizesRow D C) (show _=agreementTable 3 2 82 2 from ?_)) row
  funext j
  by_cases hj : j≤10
  · interval_cases j <;> decide
  · obtain ⟨i,rfl⟩ : ∃ i,j=i+3 := ⟨j-3,by omega⟩
    change _=degreeWeight 3 2 (i+3)
    have no : ¬(0<Nat.log 3 (i+3-1) ∧ Nat.log 3 (i+3-1)∣2 ∧ i+3=3^(Nat.log 3 (i+3-1))+1) := by
      rintro ⟨pe,dv,eq⟩
      have le := Nat.le_of_dvd (by decide : 0<2) dv
      have cases : Nat.log 3 (i+3-1)=1 ∨ Nat.log 3 (i+3-1)=2 := by omega
      rcases cases with h | h <;> rw [h] at eq <;> omega
    rw [degreeWeight,if_neg no,if_neg (show i+3≠0 by omega),if_neg (show i+3≠1 by omega),
      if_neg (show i+3≠2 by omega),if_neg (show i+3≠4 by omega),if_neg (show i+3≠10 by omega)]

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.quadratic_labelled_rows
#print axioms Erdos722.CircleAgreementSets.order_ten_to_eighty_two
