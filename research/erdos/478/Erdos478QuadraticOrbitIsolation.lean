import Erdos478PolynomialRootPeriodTest
import Erdos478LocalRootReduction

/-! A checked modular certificate determines the exact fixed-root count in
every splitting field of the reduction. -/

namespace Erdos478.FrobeniusCertificates
open Polynomial LocalWitness

/-- The two monic factors are encoded by omitting their leading ones.
The auxiliary polynomials certify separability and exclude fixed roots on
the second factor. Bits are least significant first. -/
def passes (q k d : ℕ) (u v A B C D : List ℕ) (bs : List Bool) : Prop :=
  2≤u.length ∧ u.length+2=k ∧ v.length=2 ∧ exponent bs=q^d ∧
  reduced (gapVector q k)=reduced (times q (u++[1]) (v++[1])) ∧
  checkUnit q (gapVector q k) (derivativeCoeffs q (gapVector q k)) A B ∧
  reduced (powerResidue q u bs)=reduced [0,1] ∧
  checkUnit q (v++[1]) (plus q (powerResidue q v bs) [0,negateCoeff q 1]) C D

theorem monic_degree {R : Type*} [Field R] (u : List ℕ) :
    (poly (R:=R) (u++[1])).Monic ∧ (poly (R:=R) (u++[1])).natDegree=u.length := by
  induction u with
  | nil => simp [poly,val]
  | cons a u ih =>
    let G := poly (R:=R) (u++[1])
    have hm : G.Monic := ih.1
    have nd : G.natDegree=u.length := ih.2
    have lt : (C (a:R)).degree < (X*G).degree := by
      apply degree_C_le.trans_lt
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero hm.ne_zero),natDegree_X_mul hm.ne_zero,nd]
      exact_mod_cast Nat.zero_lt_succ u.length
    change ((a:R[X])+ X*G).Monic ∧ ((a:R[X])+ X*G).natDegree=u.length+1
    rw [←map_natCast (C : R →+* R[X]) a]
    exact ⟨(monic_X.mul hm).add_of_right lt,by rw [natDegree_C_add,natDegree_X_mul hm.ne_zero,nd]⟩

theorem passes_separable {R : Type*} [Field R] {q k d : ℕ} [CharP R q] (qp : 0<q)
    {u v A B C D : List ℕ} {bs : List Bool} (h : passes q k d u v A B C D bs) :
    (descPochhammer R k-1).Separable := by
  rw [←gap_polynomial q qp k]
  exact separable_of_unit q h.2.2.2.2.2.1

theorem passes_count {R : Type*} [Field R] {q k d : ℕ} [CharP R q] (qp : 0<q)
    {u v A B C D : List ℕ} {bs : List Bool} (h : passes q k d u v A B C D bs)
    (split : (descPochhammer R k-1).Splits) :
    Nat.card {x : Roots (descPochhammer R k-1) // x.val^(q^d)=x.val}+2=k := by
  classical
  have sep := passes_separable (R:=R) qp h
  obtain ⟨hu,card,hv,bits,fac,_,fix,unit⟩ := h
  let F := descPochhammer R k-1
  let G := poly (R:=R) (u++[1])
  have gm : G.Monic := (monic_degree u).1
  have gn : G.natDegree=u.length := (monic_degree u).2
  have fact : F=G*poly (v++[1]) := by
    rw [show F=poly (gapVector q k) from (gap_polynomial q qp k).symm]
    exact (val_eq (X:R[X]) fac).trans (val_times q X _ _)
  have dv : G∣F := ⟨_,fact⟩
  have fne : F≠0 := (fact ▸ mul_ne_zero gm.ne_zero (monic_degree v).1.ne_zero)
  have gs := split.of_dvd fne dv
  have sepg := sep.of_dvd dv
  have char (x : R) : x∈G.roots.toFinset ↔ x∈F.roots.toFinset ∧ x^(q^d)=x := by
    rw [Multiset.mem_toFinset,Multiset.mem_toFinset,mem_roots gm.ne_zero,mem_roots fne,IsRoot,IsRoot]
    change (poly (u++[1])).eval x=0 ↔ (descPochhammer R k-1).eval x=0 ∧ _
    rw [eval_poly,eval_sub,eval_one,←gap_value q qp x k,←bits]
    exact fixed_root_test q k qp u v C D bs hu (by omega) fac fix unit x
  let E : Roots G ≃ {x : Roots F // x.val^(q^d)=x.val} :=
    (Equiv.subtypeEquivRight char).trans (Equiv.subtypeSubtypeEquivSubtypeInter _ _).symm
  rw [←Nat.card_congr E,Nat.card_eq_fintype_card,Fintype.card_coe,Multiset.toFinset_card_of_nodup (nodup_roots sepg),
    ←gs.natDegree_eq_card_roots,gn,card]

#print axioms passes_separable
#print axioms passes_count
end Erdos478.FrobeniusCertificates
