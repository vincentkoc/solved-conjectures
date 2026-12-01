import CunninghamJonesLocalMultiplierHeight

/-! Local exponent restrictions for the fourth Jones parameter, allowing a
cofactor of arbitrary size and prime support. -/

namespace CunninghamChain.CyclicJones

/-- The larger of the two Fermat-quotient heights at the multiplier primes. -/
def fermatHeight (q : ℕ) := max (padicValNat q (11^(q-1)-1)) (padicValNat q (31^(q-1)-1))

private theorem global_return {b q D M : ℕ} [Fact q.Prime] (odd : Odd q) (large : 1<b)
    (free : b.Coprime q) (dp : 0<D) (ret : b^D ≡ 1 [MOD M]) :
    let e := (q-1)*D
    1<b^e ∧ b^e ≡ 1 [MOD M] ∧ q∣b^e-1 ∧
      padicValNat q (b^e-1)=padicValNat q (b^(q-1)-1)+padicValNat q D := by
  have hp : q.Prime := Fact.out
  have qp : 0<q-1 := Nat.sub_pos_of_lt hp.one_lt
  have fb : 1<b^(q-1) := Nat.one_lt_pow qp.ne' large
  have level : b^(q-1) ≡ 1 [MOD q] := by simpa only [Nat.totient_prime hp] using Nat.ModEq.pow_totient free
  have h₀ := (Nat.modEq_iff_dvd' fb.le).mp level.symm
  have big := Nat.one_lt_pow (Nat.mul_ne_zero qp.ne' dp.ne') large
  have qm : b^((q-1)*D) ≡ 1 [MOD q] := by simpa [pow_mul] using level.pow D
  refine ⟨big,?_,(Nat.modEq_iff_dvd' big.le).mp qm.symm,?_⟩
  · rw [Nat.mul_comm,pow_mul]
    simpa using ret.pow (q-1)
  · rw [pow_mul]
    exact return_height odd fb h₀ dp

/-- D can be any simultaneous return exponent modulo the prime-free cofactor.
Only its q-adic order matters in the final obstruction. -/
theorem cofactor_return_bound {j q a M D : ℕ} [Fact q.Prime]
    (odd : Odd q) (hj : 0<j) (cls : 30∣j+1) (deg : j+1=M*q^a) (cop : M.Coprime q)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    (dp : 0<D) (r₁ : 11^D ≡ 1 [MOD M]) (r₂ : 31^D ≡ 1 [MOD M])
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    q^(a-(fermatHeight q+padicValNat q D)) ≤ 402 := by
  let H := fermatHeight q+padicValNat q D
  change q^(a-H)≤402
  by_cases low : a≤H
  · simp [Nat.sub_eq_zero_of_le low]
  have mp : 0<M := Nat.pos_of_ne_zero (fun h => by simp [h] at deg)
  have hp : q.Prime := Fact.out
  have qdv : q∣j+1 := deg ▸ (dvd_pow_self q (by omega : a≠0)).trans (dvd_mul_left ..)
  let e := (q-1)*D
  obtain ⟨bx,xm,xq,xv⟩ := global_return odd (by decide : 1<11) (c₁.of_dvd_right qdv) dp r₁
  obtain ⟨by',ym,yq,yv⟩ := global_return odd (by decide : 1<31) (c₂.of_dvd_right qdv) dp r₂
  have xbound : padicValNat q (11^e-1)≤H := xv.le.trans (Nat.add_le_add_right (le_max_left ..) _)
  have ybound : padicValNat q (31^e-1)≤H := yv.le.trans (Nat.add_le_add_right (le_max_right ..) _)
  let k := a-H
  have sum : H+k=a := by dsimp [k];omega
  have eq : j+1=M*q^H*q^k := by rw [Nat.mul_assoc,←pow_add,sum,←deg]
  have free : (11^e).Coprime (M*q^H*q^k) := eq ▸ c₁.pow_left e
  obtain ⟨i,z,same,returns⟩ := local_common_power odd mp cop bx by' xm ym xq yq xbound ybound free
  have agreement : (31 : ZMod (j+1))^(e*z)=11^(e*i) := by
    rw [eq]
    simpa only [e,Nat.cast_pow,Nat.cast_ofNat,pow_mul] using same.symm
  obtain ⟨u,v,up,vp,ub,vb,period⟩ := common_multiplier_period hj cls red c₁ c₂ agreement rfl
  have ret := returns (u.lcm v) (Nat.pos_of_ne_zero (Nat.lcm_ne_zero up.ne' vp.ne')) (by
    rw [eq] at period
    simpa only [Nat.cast_pow,Nat.cast_ofNat,←pow_mul] using period)
  rcases period_prime_power hp up vp ret with du|dv
  · exact (Nat.le_of_dvd up du).trans ub
  · exact (Nat.le_of_dvd vp dv).trans (by omega)

/-- Euler's totient always supplies a simultaneous return modulo the cofactor. -/
theorem cofactor_totient_bound {j q a M : ℕ} [Fact q.Prime]
    (odd : Odd q) (hj : 0<j) (cls : 30∣j+1) (deg : j+1=M*q^a) (cop : M.Coprime q)
    (c₁ : Nat.Coprime 11 (j+1)) (c₂ : Nat.Coprime 31 (j+1))
    (red : ¬Irreducible ((jonesSumPolynomial 342 j).map (Int.castRingHom ℚ))) :
    q^(a-(fermatHeight q+padicValNat q M.totient))≤402 := by
  have mp : 0<M := Nat.pos_of_ne_zero (fun h => by simp [h] at deg)
  have dvd : M∣j+1 := deg ▸ dvd_mul_right ..
  exact cofactor_return_bound odd hj cls deg cop c₁ c₂ (Nat.totient_pos.mpr mp)
    (Nat.ModEq.pow_totient (c₁.of_dvd_right dvd)) (Nat.ModEq.pow_totient (c₂.of_dvd_right dvd)) red

#print axioms fermatHeight
#print axioms cofactor_return_bound
#print axioms cofactor_totient_bound

end CunninghamChain.CyclicJones
