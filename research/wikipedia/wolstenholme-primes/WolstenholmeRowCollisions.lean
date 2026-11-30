import WolstenholmeCentralCalibration

/-! All-power collision laws for rows whose central test fails at the fourth power. -/
namespace WolstenholmePrime.BinomialRows

private theorem shifted_exact_order {p d t : ℤ} (hp : Prime p) {e M : ℕ} (bound : e<M)
    (lower : p^e ∣ d) (upper : ¬p^(e+1) ∣ d) :
    ∃ w : ℤ, d+p^M*t=p^e*w ∧ ¬p ∣ w := by
  obtain ⟨v,rfl⟩ := lower
  refine ⟨v+p^(M-e)*t,?_,?_⟩
  · rw [mul_add,← mul_assoc,← pow_add,Nat.add_sub_of_le bound.le]
  · intro z
    have extra : p ∣ p^(M-e)*t := dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) t
    have dv : p ∣ v := (dvd_add_left extra).mp z
    exact upper (by rw [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero e hp.ne_zero)];exact dv)

theorem collision_of_calibration {p e M : ℕ} (hp : p.Prime) (odd : 2<p) (he : e<M)
    (low : row p 1 ≡ 1 [MOD p^e]) (high : ¬row p 1 ≡ 1 [MOD p^(e+1)]) (a b k : ℕ)
    (cal : ∃ t : ℤ, 2*((p-1).factorial:ℤ)*((row p b:ℤ)-row p a) =
      (shape b-shape a)*(((p-1).factorial:ℤ)*((row p 1:ℤ)-1)+(p:ℤ)^M*t)) :
    row p a ≡ row p b [MOD p^(e+k)] ↔
      a*(a+1) ≡ b*(b+1) [MOD p^k] := by
  have prime := Nat.prime_iff_prime_int.mp hp
  have ntwo : ¬ (p:ℤ) ∣ 2 := by
    exact_mod_cast (show ¬p ∣ 2 from fun d => (not_le.mpr odd) (Nat.le_of_dvd (by decide) d))
  let F : ℤ := (p-1).factorial
  have nf : ¬ (p:ℤ) ∣ F := by
    exact fun div => (hp.coprime_iff_not_dvd.mp (hp.coprime_factorial_of_lt (show p-1<p by omega)))
      (Int.natCast_dvd_natCast.mp div)
  have n2f : ¬ (p:ℤ) ∣ 2*F := fun h => (prime.dvd_mul.mp h).elim ntwo nf
  have cv (j : ℕ) : row p 1 ≡ 1 [MOD p^j] ↔
      (p:ℤ)^j ∣ F*((row p 1:ℤ)-1) := by
    rw [show (row p 1 ≡ 1 [MOD p^j]) ↔ (1 ≡ row p 1 [MOD p^j]) from ⟨fun h => h.symm, fun h => h.symm⟩,
      Nat.modEq_iff_dvd,Int.natCast_pow,Int.natCast_one,mul_comm F,
      prime_power_cancel prime nf]
  obtain ⟨t,ht⟩ := cal
  obtain ⟨w,hw,unit⟩ := shifted_exact_order (t:=t) prime he ((cv e).mp low)
    (fun d => high ((cv (e+1)).mpr d))
  change 2*F*((row p b:ℤ)-row p a)=(shape b-shape a)*(F*((row p 1:ℤ)-1)+(p:ℤ)^M*t) at ht
  rw [hw] at ht
  rw [Nat.modEq_iff_dvd,Nat.modEq_iff_dvd,Int.natCast_pow,Int.natCast_pow]
  change (p:ℤ)^(e+k) ∣ (row p b:ℤ)-row p a ↔ (p:ℤ)^k ∣ shape b-shape a
  rw [← prime_power_cancel (x:=(row p b:ℤ)-row p a) prime n2f (e+k),
    mul_comm _ (2*F),ht,show (shape b-shape a)*((p:ℤ)^e*w)=(p:ℤ)^e*((shape b-shape a)*w) by ring,
    pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ prime.ne_zero),prime_power_cancel prime unit]

theorem collision_of_central_order {p e : ℕ} (hp : p.Prime) (odd : 2<p) (he : e<4)
    (low : row p 1 ≡ 1 [MOD p^e]) (high : ¬row p 1 ≡ 1 [MOD p^(e+1)]) (a b k : ℕ) :
    row p a ≡ row p b [MOD p^(e+k)] ↔
      a*(a+1) ≡ b*(b+1) [MOD p^k] := by
  obtain ⟨h,ph⟩ := hp.odd_of_ne_two (by omega)
  exact collision_of_calibration hp odd he low high a b k (central_secants h p (by omega) b a)

#print axioms WolstenholmePrime.BinomialRows.collision_of_calibration
#print axioms WolstenholmePrime.BinomialRows.collision_of_central_order

end WolstenholmePrime.BinomialRows
