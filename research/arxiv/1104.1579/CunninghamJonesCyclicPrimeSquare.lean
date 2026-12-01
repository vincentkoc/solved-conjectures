import CunninghamJonesCyclicFrobenius

/-! A common prime-power exponent preserves the two prime factors of weight 341 squared. -/
namespace CunninghamChain.CyclicJones

theorem prime_square_transport {p N : ℕ} [Fact p.Prime] (cop : p.Coprime N)
    {t : ZMod N} {i : ℕ} (ht : t=(p:ZMod N)^i) (x y : Cyc ℤ N)
    (mass : (p : Cyc ℤ N)^2 ∣ x*y) : (p : Cyc ℤ N)^2∣scale t x*y := by
  let z := scale t x
  let w := scale t y
  let φ := reduce (N:=N) p
  have prod : (p : Cyc ℤ N)^2 ∣ z*w := by
    rcases mass with ⟨c,hc⟩
    exact ⟨scale t c, by simpa [z,w] using congrArg (scale t) hc⟩
  have action (u : Cyc ℤ N) : φ (scale t u)=(φ u)^(p^i) := by
    rw [show φ=reduce p from rfl,reduce_scale,ht,frobenius_scale]
  have hp := (Fact.out : Nat.Prime p).one_lt
  by_cases hN : N=0
  · subst N
    simp at cop
    omega
  have hn := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hN)
  have e : 0<p^i := pow_pos (by omega) _
  have periodSize : 1<p^N.totient := Nat.one_lt_pow (by omega) (by omega)
  have unit : (p:ZMod N)^N.totient=1 := by
    simpa using (ZMod.natCast_eq_natCast_iff ..).mpr (Nat.ModEq.pow_totient cop)
  have period := frobenius_scale p N.totient (φ y)
  rw [unit,scale_one] at period
  have run := square_lift φ (p : Cyc ℤ N) x y z w (p^N.totient-2) (p^i-1)
    (reduction_kernel p) mass prod
    (by simpa [Nat.sub_add_cancel e] using action x)
    (by simpa [Nat.sub_add_cancel e] using action y)
  apply run
  rw [←pow_succ',show p^N.totient-2+1+1=p^N.totient by omega]
  exact period.symm

theorem transport_341 {N : ℕ} (c₁ : Nat.Coprime 11 N) (c₂ : Nat.Coprime 31 N)
    {t : ZMod N} {i j : ℕ} (h₁ : t=11^i) (h₂ : t=31^j) (x y : Cyc ℤ N)
    (mass : x*y=341^2) : (341: Cyc ℤ N)^2∣scale t x*y := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  let : Fact (Nat.Prime 31) := ⟨by decide⟩
  have a := prime_square_transport c₁ h₁ x y (by rw [mass]; exact ⟨961,by norm_num⟩)
  have b := prime_square_transport c₂ h₂ x y (by rw [mass]; exact ⟨121,by norm_num⟩)
  have cop : IsCoprime (121 : Cyc ℤ N) 961 := by
    exact ⟨413,-52,by norm_num⟩
  have combine := cop.mul_dvd (show (121:Cyc ℤ N) ∣ _ from by norm_num at a ⊢;exact a)
    (show (961:Cyc ℤ N) ∣ _ from by norm_num at b ⊢;exact b)
  norm_num at combine ⊢
  exact combine

#print axioms prime_square_transport
#print axioms transport_341
end CunninghamChain.CyclicJones
