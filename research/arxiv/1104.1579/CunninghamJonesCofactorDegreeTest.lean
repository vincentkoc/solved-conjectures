import CunninghamJonesPrimitiveOddBlock
import CunninghamJonesFiniteBinaryBlocks
import CunninghamJonesDyadicDegrees

/-! Reducibility at a degree with primitive prime odd part is detected by one factor degree. -/
namespace CunninghamChain.JonesDegreeTests
open Polynomial JonesFactorCounting
open scoped Polynomial

theorem one_small_degree {a q : ℕ} (hp : q.Prime) (odd : Odd q)
    (ord : orderOf (2:ZMod q)=q-1) (h : ℕ) {A B : ℤ[X]}
    (ma : A.Monic) (mb : B.Monic) (eq : A*B=jonesSumPolynomial (4*a+2) (2^h*q)) :
    A.natDegree≤2^h ∨ B.natDegree≤2^h := by
  let D := 2^h
  let ad := A.map (Int.castRingHom ℤ_[2])
  let bd := B.map (Int.castRingHom ℤ_[2])
  let ar := ad.map PadicInt.toZMod
  let br := bd.map PadicInt.toZMod
  let G := cyclotomic q (ZMod 2)
  have pos : 0<D := by dsimp [D];positivity
  have jp := Nat.mul_pos pos hp.pos
  have fac : ad*bd=finiteModel (4*a+2) (D*q) := by
    dsimp [ad,bd,finiteModel]
    rw [←Polynomial.map_mul,eq]
  have cop : IsCoprime ar br := finite_factor_reductions_coprime jp (dvd_of_eq fac)
  have binary : ar*br=(finiteModel (4*a+2) (D*q)).map PadicInt.toZMod := by
    exact (Polynomial.map_mul ..).symm.trans (congrArg (Polynomial.map PadicInt.toZMod) fac)
  have dv : G^D∣ar*br := binary ▸ cyclotomic_power_in_binary hp h (finite_binary a (D*q))
  have dg : (G^D).natDegree=D*(q-1) := by rw [natDegree_pow,natDegree_cyclotomic,Nat.totient_prime hp]
  have da : ar.natDegree=A.natDegree :=
    ((ma.map _).natDegree_map _).trans (ma.natDegree_map _)
  have db : br.natDegree=B.natDegree :=
    ((mb.map _).natDegree_map _).trans (mb.natDegree_map _)
  have sum : A.natDegree+B.natDegree=D*q := by rw [←ma.natDegree_mul mb,eq,(jonesSumPolynomial_shape ..).1]
  have total : D*(q-1)+D=D*q := by rw [←Nat.mul_succ,show (q-1).succ=q by have := hp.pos;omega]
  rcases prime_power_on_one_side cop (binary_cyclotomic_irreducible hp odd ord) dv with left|right
  · have le := natDegree_le_of_dvd left (((ma.map _).map _).ne_zero)
    rw [dg,da] at le
    exact Or.inr (by change B.natDegree≤D;omega)
  · have le := natDegree_le_of_dvd right (((mb.map _).map _).ne_zero)
    rw [dg,db] at le
    exact Or.inl (by change A.natDegree≤D;omega)

theorem irreducible_iff_no_block_divisor {m q : ℕ} (hm : m%4=2)
    (hp : q.Prime) (odd : Odd q) (ord : orderOf (2:ZMod q)=q-1) (h : ℕ) :
    Irreducible ((jonesSumPolynomial m (2^h*q)).map (Int.castRingHom ℚ)) ↔
      ¬∃ A : ℤ[X], A.Monic ∧ A.natDegree=2^h ∧ A∣jonesSumPolynomial m (2^h*q) := by
  let D := 2^h
  have dp : 0<D := by dsimp [D];positivity
  have jp := Nat.mul_pos dp hp.pos
  have strict : D<D*q := by simpa using Nat.mul_lt_mul_of_pos_left hp.one_lt dp
  obtain ⟨degree,mk⟩ := jonesSumPolynomial_shape m (D*q)
  have mon := mk jp
  rw [←IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive,
    mon.irreducible_iff_natDegree]
  constructor
  · rintro ⟨_,irr⟩ ⟨A,ma,da,B,ab⟩
    have mb := ma.of_mul_monic_left (ab ▸ mon)
    have zero := irr A B ma mb ab.symm
    have e : A.natDegree+B.natDegree=D*q := by rw [←ma.natDegree_mul mb,←ab,degree]
    change A.natDegree=D at da
    omega
  · intro no
    refine ⟨fun e=>?_ ,?_⟩
    · rw [e,natDegree_one] at degree
      omega
    intro A B ma mb fac
    have av : A∣jonesSumPolynomial m (D*q) := ⟨B,fac.symm⟩
    have bv : B∣jonesSumPolynomial m (D*q) := ⟨A,fac.symm.trans (mul_comm ..)⟩
    have ad := jones_dyadic_factor_degree hm odd ma av
    have bd := jones_dyadic_factor_degree hm odd mb bv
    have rep : 4*(m/4)+2=m := by omega
    have small := one_small_degree hp odd ord h ma mb (by rw [rep];exact fac)
    by_contra! bad
    rcases small with lo|lo
    · have ge := Nat.le_of_dvd (Nat.pos_of_ne_zero bad.1) ad
      exact no ⟨A,ma,le_antisymm lo ge,av⟩
    · have ge := Nat.le_of_dvd (Nat.pos_of_ne_zero bad.2) bd
      exact no ⟨B,mb,le_antisymm lo ge,bv⟩

#print axioms irreducible_iff_no_block_divisor
end CunninghamChain.JonesDegreeTests
