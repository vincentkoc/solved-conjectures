import CunninghamJonesDyadicRadius

/-! The entire dyadic divisor of the evaluation at −2 belongs to the
factor with even constant coefficient. -/
namespace CunninghamChain.JonesDyadic
open Polynomial
open scoped Polynomial

theorem signed_evaluation {t : ℕ} (ho : Odd t) (j : ℕ) :
    3*(jonesSumPolynomial (jonesConstant t) j).eval (-2) =
      (2:ℤ)^(t+1)-(-2)^(j+1) := by
  let m := jonesConstant t
  have h := congrArg (fun p : ℤ[X] => p.eval (-2)) (jones_geometric_map (RingHom.id ℤ) m j)
  simp only [Polynomial.map_id,eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,
    RingHom.id_apply] at h
  have rel : 3*(m:ℤ)=2*(2^t+1) := by exact_mod_cast constant_relation ho
  rw [pow_succ 2 t]
  change 3*(jonesSumPolynomial m j).eval (-2) = _
  linarith

theorem evaluation_dvd {t j : ℕ} (ho : Odd t) :
    (2:ℤ)^(min t j+1) ∣ (jonesSumPolynomial (jonesConstant t) j).eval (-2) := by
  have c : IsCoprime (2:ℤ) 3 := ⟨-1,1,by norm_num⟩
  apply c.pow_left.dvd_of_dvd_mul_left
  rw [signed_evaluation ho]
  apply dvd_sub
  · exact pow_dvd_pow _ (by omega)
  · exact pow_dvd_pow_of_dvd_of_le (by norm_num : (2:ℤ) ∣ -2) (by omega)

theorem evaluation_ne_zero {t j : ℕ} (ho : Odd t) (hne : j≠t) :
    (jonesSumPolynomial (jonesConstant t) j).eval (-2)≠0 := by
  intro hz
  have eq := signed_evaluation ho j
  rw [hz,mul_zero,eq_comm,sub_eq_zero] at eq
  have hh := congrArg Int.natAbs eq
  simp only [Int.natAbs_pow,Int.natAbs_neg,show (2:ℤ).natAbs=2 by rfl] at hh
  have ex := Nat.pow_right_injective (by decide : 2≤2) hh
  omega

theorem constant_residue {t : ℕ} (ht : 0<t) (ho : Odd t) :
    (jonesConstant t:ℤ)%4=2 := by
  have dv : 2∣2^t := dvd_pow_self _ (by omega)
  obtain ⟨x,hx⟩ := dv
  have rel := constant_relation ho
  omega

theorem odd_cofactor {t j : ℕ} (ht : 0<t) (ho : Odd t) {A B : ℤ[X]}
    (hab : jonesSumPolynomial (jonesConstant t) j=A*B) (he : 2∣A.coeff 0) :
    ¬(2∣B.coeff 0) := by
  have eq := congrArg (fun p : ℤ[X] => p.coeff 0) hab
  simp [mul_coeff_zero,jonesSumPolynomial,finsetSum_coeff,coeff_X_pow] at eq
  rintro ⟨b,hb⟩
  obtain ⟨a,ha⟩ := he
  have dv : (4:ℤ)∣(jonesConstant t:ℤ) := ⟨a*b,by rw [eq,ha,hb];ring⟩
  have := constant_residue ht ho
  omega

theorem factor_evaluation_dvd {t j : ℕ} (ht : 0<t) (ho : Odd t) {A : ℤ[X]}
    (dv : A∣jonesSumPolynomial (jonesConstant t) j) (he : 2∣A.coeff 0) :
    (2:ℤ)^(min t j+1)∣A.eval (-2) := by
  obtain ⟨B,hb⟩ := dv
  have hb0 := odd_cofactor ht ho hb he
  have hmod := sub_dvd_eval_sub 0 (-2:ℤ) B
  have hmod' : (2:ℤ)∣B.coeff 0-B.eval (-2) := by
    simpa only [sub_neg_eq_add,zero_add,←coeff_zero_eq_eval_zero] using hmod
  obtain ⟨u,hu⟩ := hmod'
  have hodd : B.eval (-2)%2=1 := by omega
  have c : IsCoprime (2:ℤ) (B.eval (-2)) :=
    ⟨-(B.eval (-2)/2),1,by omega⟩
  have h := evaluation_dvd (j:=j) ho
  rw [hb,eval_mul] at h
  exact c.pow_left.dvd_of_dvd_mul_right h

theorem even_factor_degree {t j k : ℕ} (ht : 3≤t) (ho : Odd t) (hne : j≠t)
    (hk : t<k*j) {A : ℤ[X]} (ha : A.Monic) (ad : 0<A.natDegree)
    (dv : A∣jonesSumPolynomial (jonesConstant t) j) (he : 2∣A.coeff 0) :
    min t j+1 < (k+1)*A.natDegree := by
  have h := factor_evaluation_dvd (by omega : 0<t) ho dv he
  have nz : A.eval (-2)≠0 := by
    intro hz
    obtain ⟨B,hB⟩ := dv
    apply evaluation_ne_zero ho hne
    rw [hB,eval_mul,hz,zero_mul]
  have hh := Nat.le_of_dvd (Int.natAbs_pos.mpr nz) (Int.natAbs_dvd_natAbs.mpr h)
  simp only [Int.natAbs_pow,show (2:ℤ).natAbs=2 by rfl] at hh
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    (hh.trans_lt (evaluation_upper ht ho hk ha ad dv))

#print axioms signed_evaluation
#print axioms factor_evaluation_dvd
#print axioms even_factor_degree
end CunninghamChain.JonesDyadic
