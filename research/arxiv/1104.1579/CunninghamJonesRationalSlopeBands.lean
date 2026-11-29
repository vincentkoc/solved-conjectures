import CunninghamJonesSlopeConstantBounds
import CunninghamJonesSlopeRounding

/-! Bounded-degree rational factors near a positive rational ratio of degree to parameter. -/
namespace CunninghamChain.JonesSlope
open Polynomial
open scoped Polynomial

theorem lift_monic_factor {m j : ℕ} (hj : 0<j) {F : ℚ[X]} (hf : F.Monic)
    (dv : F∣(jonesSumPolynomial m j).map (Int.castRingHom ℚ)) :
    ∃ A : ℤ[X], A.Monic ∧ A∣jonesSumPolynomial m j ∧ A.map (Int.castRingHom ℚ)=F := by
  have mon := (jonesSumPolynomial_shape m j).2 hj
  obtain ⟨A,eq⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ mon dv
  rw [hf.leadingCoeff,C_1,mul_one] at eq
  have am : A.Monic := (Int.cast_injective (α:=ℚ)).monic_map_iff.mpr (eq ▸ hf)
  exact ⟨A,am,mon.dvd_of_fraction_map_dvd_fraction_map am (eq ▸ dv),eq⟩

private theorem constant_two {t j b e : ℕ} (ht : 7≤t) (ot : Odd t) (hj : 0<j) (bp : 0<b)
    {A : ℤ[X]} (ha : A.Monic) (ad : 0<A.natDegree) (dv : A∣jonesSumPolynomial (jonesConstant t) j)
    (rounded : (A.coeff 0).natAbs^b=2^e) : A.coeff 0=2 := by
  let m := jonesConstant t
  have pw := Nat.pow_le_pow_right (by decide : 0<2) ht
  have hm : 3≤ m := by dsimp [m,jonesConstant];omega
  have pos := (jones_factor_constant_congruence hm hj ha ad dv).1
  have big := jones_factor_constant_gt_one (by omega : 2≤ m) ha dv ad
  let c := (A.coeff 0).natAbs
  have cd : c∣2^e := rounded ▸ dvd_pow_self _ bp.ne'
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp cd
  have divides : c∣m := by
    obtain ⟨B,hB⟩ := dv
    have eq : (m:ℤ)=A.coeff 0*B.coeff 0 := by
      simpa [m,jonesSumPolynomial,mul_coeff_zero,finsetSum_coeff,coeff_X_pow] using
        congrArg (fun f : ℤ[X] => f.coeff 0) hB
    exact ⟨(B.coeff 0).natAbs,by simpa [c,Int.natAbs_mul] using congrArg Int.natAbs eq⟩
  have d3 : 3∣2^t+1 := by simpa using ot.nat_add_dvd_pow_add_pow 2 1
  have pm : 3*m=2*(2^t+1) := by dsimp [m,jonesConstant];have := Nat.div_mul_cancel d3;omega
  have teven : 2∣2^t := dvd_pow_self _ (by omega)
  have nofour : ¬4∣m := by omega
  have ku : k<2 := by
    by_contra! more
    apply nofour
    apply dvd_trans _ divides
    rw [hk]
    exact pow_dvd_pow 2 more
  have kl : k≠0 := by
    rintro rfl
    change 1<c at big
    rw [hk] at big
    omega
  have eq : c=2 := by rw [hk,show k=1 by omega,pow_one]
  change (A.coeff 0).natAbs=2 at eq
  omega

/-- The explicit rounding threshold excludes every positive-degree monic rational factor
in the band, apart from the prescribed linear factor on the diagonal. -/
theorem rational_band {a b h t j : ℕ} (ht : 7≤t) (ot : Odd t) (hj : 0<j) (bp : 0<b)
    (left : a*j≤b*t+h) (right : b*t≤a*j+h) (short : j<t*(t+1))
    {F : ℚ[X]} (hf : F.Monic) (fd : 0<F.natDegree)
    (dv : F∣(jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))
    (cut : 2^(a*F.natDegree)*((h+a+2*b)*F.natDegree+1)≤j) :
    j=t ∧ a=b ∧ F=X+C 2 := by
  obtain ⟨A,ha,divA,rfl⟩ := lift_monic_factor hj hf dv
  rw [ha.natDegree_map] at fd cut
  have ⟨lo,up⟩ := constant_bounds (by omega : 3≤t) ot ha divA
  have big := jones_factor_constant_gt_one (m:=jonesConstant t) (by
    have := Nat.pow_le_pow_right (by decide : 0<2) ht
    unfold jonesConstant;omega) ha divA fd
  have rounded := round_base (by omega : 2≤t) (by omega : 0<(A.coeff 0).natAbs) lo up left right cut
  have two := constant_two ht ot hj bp ha fd divA rounded
  have cls := jones_constant_two_degree_class (by omega : 5≤t) ot hj ha divA two
  have ts : t<t*(t+1) := by nlinarith
  have jEq : j=t := by simpa only [Nat.ModEq,Nat.mod_eq_of_lt short,Nat.mod_eq_of_lt ts] using cls
  subst j
  have ceil := jones_factor_degree_ceiling (by omega : 3≤t) ot ha divA two
  have deg : A.natDegree=1 := by
    by_contra! ne
    have h := Nat.mul_le_mul_left (t-2) (by omega : 2≤A.natDegree)
    omega
  rw [two,show (2:ℤ).natAbs=2 by decide,deg,mul_one] at rounded
  have same := Nat.pow_right_injective (by decide : 2≤2) rounded
  refine ⟨rfl,same.symm,?_⟩
  rw [ha.eq_X_add_C deg,two]
  simp only [Polynomial.map_add,map_X,map_C,Int.coe_castRingHom,Int.cast_ofNat]

#print axioms lift_monic_factor
#print axioms rational_band
end CunninghamChain.JonesSlope
