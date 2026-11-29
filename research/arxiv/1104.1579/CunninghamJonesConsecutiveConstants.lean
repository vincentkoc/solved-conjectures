import CunninghamJonesComplementaryOrders

/-! Signed complementary resultants force consecutive factor constants when the degree
is coprime to the totient of the coefficient. -/
namespace CunninghamChain.JonesRoughDegrees
open Polynomial
noncomputable section

private theorem cancel_power {v j : ℕ} (hj : 0<j) (hc : j.Coprime v.totient)
    {z : ZMod v} (hz : z^j=1) : z=1 := by
  have hu := (isOfFinOrder_iff_pow_eq_one.mpr ⟨j,hj,hz⟩).isUnit
  have d : orderOf z ∣ v.totient := by
    rw [←hu.unit_spec,orderOf_units]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_totient hu.unit)
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes hc (orderOf_dvd_of_pow_eq_one hz) d)

private theorem small_constant {m j u v : ℕ} (hj : 0<j) (hu : 1<u) (hv : u≤v)
    (hc : j.Coprime v.totient) {A B : ℤ[X]} (ha : A.Monic)
    (hab : A*B=jonesSumPolynomial m j) (au : A.coeff 0=(u:ℤ)) (bv : B.coeff 0=(v:ℤ)) :
    u+1=v := by
  let : Fact (1 < v) := ⟨by omega⟩
  have signed := jones_factor_complementary_modulus hj (by omega : 1<v) ha hab bv
  rw [au,Int.cast_natCast,pow_mul,←mul_pow] at signed
  have root := cancel_power hj hc signed
  have strict : u<v := by
    by_contra! h
    obtain rfl : v=u := by omega
    simp at root
  rcases neg_one_pow_eq_or (ZMod v) A.natDegree with pos|neg
  · rw [pos,one_mul] at root
    have h := (ZMod.natCast_eq_natCast_iff u 1 v).mp (by simpa only [Nat.cast_one] using root)
    simp only [Nat.ModEq,Nat.mod_eq_of_lt strict,Nat.mod_eq_of_lt (show 1<v by omega)] at h
    omega
  · rw [neg,neg_one_mul] at root
    have z : ((u+1:ℕ):ZMod v)=0 := by push_cast; linear_combination -root
    have dvd := (ZMod.natCast_eq_zero_iff ..).mp z
    have le := Nat.le_of_dvd (by omega : 0<u+1) dvd
    omega

/-- The two consecutive factor constants satisfy the degree-plus-one congruences
from the same factorization. -/
theorem consecutive_split_of_reducible {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (hc : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ m=u*(u+1) ∧ (u : ZMod (m-1))^(j+1)=1 ∧
      ((u+1:ℕ) : ZMod (m-1))^(j+1)=1 ∧ ∃ A B : ℤ[X], A.Monic ∧
      A*B=jonesSumPolynomial m j ∧ A.coeff 0=(u:ℤ) ∧ B.coeff 0=((u+1:ℕ):ℤ) := by
  by_contra absent
  apply red
  obtain ⟨deg,monic⟩ := jonesSumPolynomial_shape m j
  have mon := monic hj
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
  apply mon.irreducible_iff_natDegree.mpr
  refine ⟨fun h => by rw [h,natDegree_one] at deg; omega,?_⟩
  intro A B ha hb hab
  by_contra! degrees
  have pos (F : ℤ[X]) (hf : F.Monic) (hd : F.natDegree ≠ 0) (div : F∣jonesSumPolynomial m j) :
      1<F.coeff 0 := by
    have := jones_factor_constant_gt_one (by omega) hf div (Nat.pos_of_ne_zero hd)
    have := (jones_factor_constant_congruence hm hj hf (Nat.pos_of_ne_zero hd) div).1
    omega
  have ap := pos A ha degrees.1 (hab ▸ dvd_mul_right ..)
  have bp := pos B hb degrees.2 (hab ▸ dvd_mul_left ..)
  let u := (A.coeff 0).toNat
  let v := (B.coeff 0).toNat
  have au : A.coeff 0=(u:ℤ) := by dsimp [u]; omega
  have bv : B.coeff 0=(v:ℤ) := by dsimp [v]; omega
  have prod : u*v=m := by
    have eq := congrArg (fun F : ℤ[X] => F.coeff 0) hab
    simp [mul_coeff_zero,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow,au,bv] at eq
    exact_mod_cast eq
  have pa := (jones_factor_constant_congruence hm hj ha (Nat.pos_of_ne_zero degrees.1) (hab ▸ dvd_mul_right ..)).2
  have pb := (jones_factor_constant_congruence hm hj hb (Nat.pos_of_ne_zero degrees.2) (hab ▸ dvd_mul_left ..)).2
  rw [au,Int.cast_natCast] at pa
  rw [bv,Int.cast_natCast] at pb
  apply absent
  rcases le_total u v with le|le
  · have cop := hc.coprime_dvd_right (Nat.totient_dvd_of_dvd (prod ▸ dvd_mul_left v u))
    have e := small_constant hj (by omega : 1<u) le cop ha hab au bv
    exact ⟨u,by omega,e ▸ prod.symm,pa,e ▸ pb,A,B,ha,hab,au,e ▸ bv⟩
  · have cop := hc.coprime_dvd_right (Nat.totient_dvd_of_dvd (prod ▸ dvd_mul_right u v))
    have e := small_constant hj (by omega : 1<v) le cop hb ((mul_comm B A).trans hab) bv au
    exact ⟨v,by omega,by rw [e,mul_comm,prod],pb,e ▸ pa,B,A,hb,(mul_comm B A).trans hab,bv,e ▸ au⟩

theorem consecutive_powers_of_reducible {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (hc : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ m=u*(u+1) ∧ (u : ZMod (m-1))^(j+1)=1 ∧
      ((u+1:ℕ) : ZMod (m-1))^(j+1)=1 := by
  obtain ⟨u,hu,prod,pa,pb,_⟩ := consecutive_split_of_reducible hm hj hc red
  exact ⟨u,hu,prod,pa,pb⟩

/-- For a positive degree coprime to φ(m), reducibility forces the coefficient
to be a product of consecutive integers, both at least two. -/
theorem consecutive_of_reducible {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (hc : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ m=u*(u+1) := by
  obtain ⟨u,hu,eq,_,_⟩ := consecutive_powers_of_reducible hm hj hc red
  exact ⟨u,hu,eq⟩

#print axioms consecutive_split_of_reducible
#print axioms consecutive_powers_of_reducible
#print axioms consecutive_of_reducible
end
end CunninghamChain.JonesRoughDegrees
