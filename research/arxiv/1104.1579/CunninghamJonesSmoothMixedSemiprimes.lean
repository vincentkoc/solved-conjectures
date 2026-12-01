import CunninghamJonesSemiprimeDegreeResidues
import CunninghamJonesFourthCyclicWitness
import CunninghamJonesFourthInitialRays

/-! Complementary constant signs and local cyclotomic degrees exclude the
four mixed semiprimes that survive the quotient certificates. -/
namespace CunninghamChain.CyclicJones.SmoothFold
open Polynomial Finset
open scoped Polynomial
set_option maxRecDepth 30000
local instance : Fact (Nat.Prime 19) := ⟨by decide⟩

private theorem check_order {n m p : ℕ} (np : 0<n) (period : (p:ZMod m)^n=1)
    (short : ∀ q : Fin (n+1), q.val.Prime → q.val∣n → (p:ZMod m)^(n/q.val)≠1) :
    orderOf (p:ZMod m)=n := by
  apply orderOf_eq_of_pow_and_pow_div_prime np period
  intro q qp qn
  exact short ⟨q,by have := Nat.le_of_dvd np qn;omega⟩ qp qn

private theorem propagate {p b j k : ℕ} (bj : b∣j) (h : k∣orderOf (p:ZMod b)) :
    k∣orderOf (p:ZMod j) := by
  have e := orderOf_map_dvd (ZMod.castHom bj (ZMod b)).toMonoidHom (p:ZMod j)
  exact h.trans (by simpa using e)

private theorem odd_left {j : ℕ} (hj : Odd j) {A B : ℤ[X]} (ha : A.Monic)
    (ab : A*B=jonesSumPolynomial 342 j) (lo : A.coeff 0=18) (hi : B.coeff 0=19) :
    ¬Even A.natDegree := by
  intro even
  have h := jones_factor_complementary_modulus (v:=19) hj.pos (by decide) ha ab hi
  rw [lo,show ((18:ℤ):ZMod 19)= -1 by decide,(even.mul_right j).neg_one_pow,hj.neg_one_pow,one_mul] at h
  exact (by decide : (-1:ZMod 19)≠1) h

private theorem phase_299_19 {F : (ZMod 19)[X]} (dv : F∣∑ i ∈ range 299, (X:(ZMod 19)[X])^i) :
    F.natDegree%2=0 ∨ F.natDegree%2=0 := by
  have small : orderOf (19:ZMod 13)=12 := check_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (19:ZMod 23)=22 := check_order (by decide) (by decide) (by decide +kernel)
  have d : 2∣orderOf (19:ZMod 23) := by rw [large];decide
  exact semiprime_residues (a:=13) (b:=23) (j:=299) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (propagate (by decide : 23∣299) d) dv

private theorem phase_1199_19 {F : (ZMod 19)[X]} (dv : F∣∑ i ∈ range 1199, (X:(ZMod 19)[X])^i) :
    F.natDegree%2=0 ∨ F.natDegree%2=0 := by
  have small : orderOf (19:ZMod 11)=10 := check_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (19:ZMod 109)=36 := check_order (by decide) (by decide) (by decide +kernel)
  have d : 2∣orderOf (19:ZMod 109) := by rw [large];decide
  exact semiprime_residues (a:=11) (b:=109) (j:=1199) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (propagate (by decide : 109∣1199) d) dv

private theorem phase_5759_19 {F : (ZMod 19)[X]} (dv : F∣∑ i ∈ range 5759, (X:(ZMod 19)[X])^i) :
    F.natDegree%2=0 ∨ F.natDegree%2=0 := by
  have small : orderOf (19:ZMod 13)=12 := check_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (19:ZMod 443)=442 := check_order (by decide) (by decide) (by decide +kernel)
  have d : 2∣orderOf (19:ZMod 443) := by rw [large];decide
  exact semiprime_residues (a:=13) (b:=443) (j:=5759) (k:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (propagate (by decide : 443∣5759) d) dv

private theorem phase_9599_3 {F : (ZMod 3)[X]} (dv : F∣∑ i ∈ range 9599, (X:(ZMod 3)[X])^i) :
    F.natDegree%165=0 ∨ F.natDegree%165=28 := by
  have small : orderOf (3:ZMod 29)=28 := check_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (3:ZMod 331)=330 := check_order (by decide) (by decide) (by decide +kernel)
  have d : 165∣orderOf (3:ZMod 331) := by rw [large];decide
  exact semiprime_residues (a:=29) (b:=331) (j:=9599) (k:=165)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (propagate (by decide : 331∣9599) d) dv

private theorem phase_9599_19 {F : (ZMod 19)[X]} (dv : F∣∑ i ∈ range 9599, (X:(ZMod 19)[X])^i) :
    F.natDegree%165=0 ∨ F.natDegree%165=28 := by
  have small : orderOf (19:ZMod 29)=28 := check_order (by decide) (by decide) (by decide +kernel)
  have large : orderOf (19:ZMod 331)=165 := check_order (by decide) (by decide) (by decide +kernel)
  have d : 165∣orderOf (19:ZMod 331) := by rw [large]
  exact semiprime_residues (a:=29) (b:=331) (j:=9599) (k:=165)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by decide) (small.trans (by decide)) d
    (propagate (by decide : 331∣9599) d) dv

theorem semiprime_299 : Good 299 := by
  by_contra red
  obtain ⟨A,B,ha,_,ab,lo,hi⟩ := fourth_split (by decide : 0<299) (by decide) red
  have ar := phase_299_19 (complement_dvd_repunit (by decide : 19∣342) ab (by rw [hi];decide))
  rw [ha.natDegree_map] at ar
  exact odd_left (by decide : Odd 299) ha ab lo hi (Nat.even_iff.mpr (ar.elim id id))

theorem semiprime_1199 : Good 1199 := by
  by_contra red
  obtain ⟨A,B,ha,_,ab,lo,hi⟩ := fourth_split (by decide : 0<1199) (by decide) red
  have ar := phase_1199_19 (complement_dvd_repunit (by decide : 19∣342) ab (by rw [hi];decide))
  rw [ha.natDegree_map] at ar
  exact odd_left (by decide : Odd 1199) ha ab lo hi (Nat.even_iff.mpr (ar.elim id id))

theorem semiprime_5759 : Good 5759 := by
  by_contra red
  obtain ⟨A,B,ha,_,ab,lo,hi⟩ := fourth_split (by decide : 0<5759) (by decide) red
  have ar := phase_5759_19 (complement_dvd_repunit (by decide : 19∣342) ab (by rw [hi];decide))
  rw [ha.natDegree_map] at ar
  exact odd_left (by decide : Odd 5759) ha ab lo hi (Nat.even_iff.mpr (ar.elim id id))

theorem semiprime_9599 : Good 9599 := by
  by_contra red
  obtain ⟨A,B,ha,hb,ab,lo,hi⟩ := fourth_split (by decide : 0<9599) (by decide) red
  have ar := phase_9599_19 (complement_dvd_repunit (by decide : 19∣342) ab (by rw [hi];decide))
  have br := phase_9599_3 (complement_dvd_repunit (by decide : 3∣342) ((mul_comm ..).trans ab) (by rw [lo];decide))
  rw [ha.natDegree_map] at ar
  rw [hb.natDegree_map] at br
  have deg : A.natDegree+B.natDegree=9599 := by rw [←ha.natDegree_mul hb,ab,(jonesSumPolynomial_shape 342 9599).1]
  omega

#print axioms semiprime_299
#print axioms semiprime_1199
#print axioms semiprime_5759
#print axioms semiprime_9599
end CunninghamChain.CyclicJones.SmoothFold
