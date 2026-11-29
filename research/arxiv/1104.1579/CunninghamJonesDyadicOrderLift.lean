import Mathlib

/-! Lift a maximal order modulo an odd prime square to every higher prime power. -/
namespace CunninghamChain.JonesAuxiliary

private theorem order_dvd_iff {p a k : ℕ} :
    orderOf (a : ZMod p) ∣ k ↔ a^k ≡ 1 [MOD p] := by
  rw [orderOf_dvd_iff_pow_eq_one,←ZMod.natCast_eq_natCast_iff]
  simp

theorem order_prime_power {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 0 < a)
    (hc : a.Coprime p) (ord : orderOf (a : ZMod (p^2)) = p*(p-1)) (k : ℕ) :
    orderOf (a : ZMod (p^(k+2))) = p^(k+1)*(p-1) := by
  let N := p^(k+2)
  let d := orderOf (a : ZMod N)
  have cap : d ∣ p^(k+1)*(p-1) := by
    apply order_dvd_iff.mpr
    simpa [N,Nat.totient_prime_pow_succ hp] using Nat.ModEq.pow_totient (hc.pow_right (k+2))
  apply Nat.dvd_antisymm cap
  have congr : a^d ≡ 1 [MOD N] := order_dvd_iff.mp (dvd_refl d)
  have lower : p*(p-1) ∣ d := by
    rw [←ord]
    exact order_dvd_iff.mpr (congr.of_dvd (pow_dvd_pow p (by omega : 2 ≤ k+2)))
  have pd : p-1 ∣ d := (dvd_mul_left (p-1) p).trans lower
  obtain ⟨v,hv⟩ := pd
  let x := a^(p-1)
  have x_pos : 1 ≤ x := Nat.one_le_pow _ _ ha
  have xx : p ∣ x-1 := (Nat.modEq_iff_dvd' x_pos).mp (by
    simpa [x,Nat.totient_prime hp] using (Nat.ModEq.pow_totient hc).symm)
  have xnp : ¬p ∣ x := fun h => hp.coprime_iff_not_dvd.mp hc.symm (hp.dvd_of_dvd_pow h)
  have notsq : ¬ p^2 ∣ x-1 := by
    intro sq
    have dv : p*(p-1) ∣ p-1 := ord ▸ (order_dvd_iff (p:=p^2) (a:=a)).mpr
      ((Nat.modEq_iff_dvd' x_pos).mpr sq).symm
    have := Nat.le_of_dvd (by have := hp.two_le;omega) dv
    have le := hp.two_le
    nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_le_mul_right (p-1) le]
  obtain ⟨u,hu⟩ := (show p ∣ x-1 from xx)
  have cp : p.Coprime u := hp.coprime_iff_not_dvd.mpr (fun h => notsq (by
    rw [hu,pow_two];exact Nat.mul_dvd_mul_left p h))
  have hd : N ∣ x^v - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ x_pos)).mp (by
    simpa only [hv,pow_mul,x] using congr.symm)
  have lte := Nat.emultiplicity_pow_sub_pow hp ho xx xnp v
  simp only [one_pow] at lte
  have dq : N ∣ (x-1)*v := by
    change p^(k+2) ∣ _
    rw [pow_dvd_iff_le_emultiplicity,emultiplicity_mul hp.prime,←lte]
    exact pow_dvd_iff_le_emultiplicity.mp hd
  change p^(k+1+1) ∣ _ at dq
  rw [pow_succ,hu,mul_comm (p^(k+1)) p,mul_assoc] at dq
  have vmax : p^(k+1) ∣ v := (cp.pow_left (k+1)).dvd_of_dvd_mul_left
    ((Nat.dvd_of_mul_dvd_mul_left hp.pos dq))
  rw [hv,mul_comm (p^(k+1))]
  exact Nat.mul_dvd_mul_left _ vmax

#print axioms order_prime_power
end CunninghamChain.JonesAuxiliary
