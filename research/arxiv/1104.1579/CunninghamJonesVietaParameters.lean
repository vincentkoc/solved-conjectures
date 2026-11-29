import CunninghamJonesVietaCoefficientCount
import CunninghamJonesParameterLacunarity

/-! Application to Jones's prescribed constants with a rough odd part. -/
namespace CunninghamChain.JonesVieta
open ArithmeticFunction

/-- The least prime factor of q would be too large to divide a nonconsecutive
orbit parameter. The inequality uses the first possible orbit product. -/
def rough (q : ℕ) : Prop := q < q.minFac*((2*q.minFac)^2-1)

private theorem even_parameter {k r q : ℕ} (hk : 2≤k) (odd : Odd q)
    (eq : product k r=2*q) : 2∣k := by
  let u := (orbit k r).1
  let v := (orbit k r).2
  obtain ⟨a,ha⟩ := odd
  have prod : (u:ZMod 4)*v=2 := by
    have nat : u*v=4*a+2 := by change product k r=_; omega
    have cast := congrArg (fun n : ℕ => (n:ZMod 4)) nat
    simpa [show (4:ZMod 4)=0 by decide] using cast
  have conic : (u:ZMod 4)^2+(v:ZMod 4)^2=(k:ZMod 4)*(u*v)+1 := by
    have h : u^2+v^2=k*(u*v)+1 := orbit_conic hk r
    simpa using congrArg (fun n : ℕ => (n:ZMod 4)) h
  have tab : ∀ a b c : ZMod 4, a*b=2 → a^2+b^2=c*(a*b)+1 → c=0 ∨ c=2 := by decide +kernel
  rcases tab _ _ _ prod conic with z|t
  · have := (ZMod.natCast_eq_zero_iff ..).mp z
    omega
  · have h : k ≡ 2 [MOD 4] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using t)
    change k%4=2 at h
    omega

theorem consecutive_of_rough {q : ℕ} (odd : Odd q) (large : rough q) (exc : exceptional (2*q)) :
    ∃ u : ℕ, 1<u ∧ 2*q=u*(u+1) := by
  obtain ⟨k,r,hk,eq⟩ := orbit_of_exceptional exc
  suffices two : k=2 by
    subst k
    exact ⟨r+2,by omega,by simpa [product,orbit_two,Nat.add_assoc] using eq.symm⟩
  by_contra ne
  obtain ⟨d,hd⟩ := even_parameter hk odd eq
  have d2 : 2≤d := by omega
  have divides := parameter_dvd_product hk (r+1)
  rw [eq,hd] at divides
  have dq : d∣q := Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) divides
  have pf := Nat.minFac_le_of_dvd d2 dq
  have bound := first_le_product (by omega : 3≤k) r
  rw [eq,hd] at bound
  have left : 2*q.minFac ≤ 2*d := by omega
  have right := Nat.sub_le_sub_right (Nat.pow_le_pow_left left 2) 1
  have all := (Nat.mul_le_mul left right).trans bound
  rw [mul_assoc] at all
  exact (Nat.not_lt_of_ge (Nat.le_of_mul_le_mul_left all (by decide))) large

/-- The roughness test extends the norm obstruction to all degrees whose common
divisor with the Carmichael exponent divides two. -/
theorem prescribed_norm {t j : ℕ} (ht : 3≤t) (ot : Odd t) (hj : 0<j)
    (large : rough ((2^t+1)/3)) (small : j.gcd (carmichael (jonesConstant t)) ∣ 2)
    (red : ¬Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ))) :
    ∃ u : ℕ, 1<u ∧ 3*(2*u+1)^2=2^(t+3)+11 := by
  let q := (2^t+1)/3
  have div : 3∣2^t+1 := by simpa using ot.nat_add_dvd_pow_add_pow 2 1
  have triple : q*3=2^t+1 := Nat.div_mul_cancel div
  have hp := Nat.pow_le_pow_right (by decide : 0<2) ht
  have even : 2∣2^t := dvd_pow_self _ (by omega)
  have odd : Odd q := by rw [Nat.odd_iff]; omega
  have exc : exceptional (2*q) := ⟨by omega, j,hj,small,red⟩
  obtain ⟨u,hu,prod⟩ := consecutive_of_rough odd large exc
  refine ⟨u,hu,?_⟩
  rw [pow_add]; norm_num1
  nlinarith

def exceptionalParameter (t : ℕ) : Prop := 3≤t ∧ Odd t ∧ rough ((2^t+1)/3) ∧
  exceptional (jonesConstant t)

theorem prescribed_gap {t t' : ℕ} (a : exceptionalParameter t) (b : exceptionalParameter t')
    (lt : t<t') : 2*t<t' := by
  obtain ⟨ht,ot,ra,_,j,hj,small,red⟩ := a
  obtain ⟨ht',ot',rb,_,j',hj',small',red'⟩ := b
  obtain ⟨u,_,ea⟩ := prescribed_norm ht ot hj ra small red
  obtain ⟨v,_,eb⟩ := prescribed_norm ht' ot' hj' rb small' red'
  exact JonesParameterGap.dyadic_gap ot ot' lt ea eb

#print axioms consecutive_of_rough
#print axioms prescribed_norm
#print axioms prescribed_gap
end CunninghamChain.JonesVieta
