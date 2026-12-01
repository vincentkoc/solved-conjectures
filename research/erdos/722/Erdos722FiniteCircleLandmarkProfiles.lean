import Erdos722LabelledCircleInterpolation
import Erdos722CircleListDecodeBounds
import Erdos722FinQuadraticCircleRecognition

/-! Quadratic subline planes on the pinned Fin point sets. Every ordered
triple has the indicated multiplicity. A fourth landmark separates all its extensions. -/
namespace Erdos722.CircleInterpolation
open Finset OnePoint SublinePencils SublineEmbeddings QuadraticCircleRigidity
open scoped Classical

theorem finite_field_profile {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
    (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F] (p d n : ℕ) [Fact p.Prime] [CharP K p] [CharP L p]
    (l : Fin ((p^d)^2+1) ≃ OnePoint K) (m : Fin (p^n+1) ≃ OnePoint L)
    (ec : Fintype.card E=p^d) (fc : Fintype.card F=p^d) (sk : Fintype.card K=p^(2*d)) (sl : Fintype.card L=p^n)
    (large : 2<p^d) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ landmarkProfile D C (if 2*d∣n then 2*d else 0) := by
  classical
  have ds := Sublines.blocks_isBlockDesign E.subtype l
  have cs := Sublines.blocks_isBlockDesign F.subtype m
  rw [ec] at ds
  rw [fc] at cs
  have sq : Fintype.card K=(p^d)^2 := sk.trans (by rw [mul_comm,pow_mul])
  have ep : E≠⊤ := by
    intro eq
    have same := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [←eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ec,sq] at same
    nlinarith
  have prop := labelled_profile E F ep (ec ▸ large) l m
  have eq : Nat.card E=Nat.card F := by simpa only [Nat.card_eq_fintype_card] using ec.trans fc.symm
  rw [if_pos eq,prime_degree_hom_count (K:=K) (L:=L) p p sk sl] at prop
  refine ⟨_,_,ds,cs,?_⟩
  simpa only [true_and] using prop

theorem finite_landmark_designs (p : ℕ) [Fact p.Prime] {d n : ℕ} (pd : 0<d) (pn : 0<n) (dv : d∣n)
    (large : 2<p^d) :
    let q := p^d
    ∃ (D : Finset (Finset (Fin (q^2+1)))) (C : Finset (Finset (Fin (p^n+1)))),
      D.IsBlockDesign 3 (q+1) ∧ C.IsBlockDesign 3 (q+1) ∧ landmarkProfile D C (if 2*d∣n then 2*d else 0) := by
  classical
  let K := GaloisField p (2*d)
  let L := GaloisField p n
  let : Fintype K := Fintype.ofFinite K
  let : Fintype L := Fintype.ofFinite L
  have sk : Fintype.card K=p^(2*d) := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ (by omega)
  have sl : Fintype.card L=p^n := by rw [←Nat.card_eq_fintype_card];exact GaloisField.card p _ pn.ne'
  have sq : Fintype.card K=(p^d)^2 := sk.trans (by rw [mul_comm,pow_mul])
  let l := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sq))).symm
  let m := (Fintype.equivFinOfCardEq (Fintype.card_option.trans (congrArg (·+1) sl))).symm
  obtain ⟨E,se⟩ := scalar_at_degree p pd (dvd_mul_left d 2) sk
  obtain ⟨F,sf⟩ := scalar_at_degree p pd dv sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=p^d := by simpa only [Nat.card_eq_fintype_card] using se
  have fc : Fintype.card F=p^d := by simpa only [Nat.card_eq_fintype_card] using sf
  exact finite_field_profile E F p d n l m ec fc sk sl large

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.finite_field_profile
#print axioms Erdos722.CircleInterpolation.finite_landmark_designs
