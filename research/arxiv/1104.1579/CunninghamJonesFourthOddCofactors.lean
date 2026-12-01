import CunninghamJonesOddMultiplierExtension
import CunninghamJonesFourthBinaryRay

/-! Irreducibility on a class of arbitrary odd cofactors at the fourth Jones
parameter, extending beyond successors supported on fixed primes. -/

namespace CunninghamChain.CyclicJones

theorem fourth_odd_return_cofactor {a b c m D : ℕ} (ha : 11≤a)
    (mp : 0 < m) (h30 : Nat.Coprime 30 m) (h11 : Nat.Coprime 11 m) (h31 : Nat.Coprime 31 m)
    (odd : Odd D) (h₁ : 11^(16*D) ≡ 1 [MOD m]) (h₂ : 31^(2*D) ≡ 1 [MOD m]) :
    Good (30*smoothPart a b c*m-1) := by
  let n := 30*smoothPart a b c
  have np : 0<n := Nat.mul_pos (by decide) (smooth_positive ..)
  have pred : n*m-1+1=n*m := Nat.sub_add_cancel (Nat.mul_pos np mp)
  have two := pow_dvd_pow 2 ha
  have big : 61440∣n := by
    change 30*2^11∣30*(2^a*3^b*5^c)
    exact Nat.mul_dvd_mul_left 30 ((two.trans (dvd_mul_right ..)).trans (dvd_mul_right ..))
  have h (p : ℕ) (h30p : Nat.Coprime p 30) (h2p : p.Coprime 2) (h3p : p.Coprime 3) (h5p : p.Coprime 5) :
      p.Coprime n := h30p.mul_right (coprime_smooth h2p h3p h5p a b c)
  have base : n.Coprime m := (h _ h30.symm (h30.of_dvd_left (by decide : 2∣30)).symm
    (h30.of_dvd_left (by decide : 3∣30)).symm (h30.of_dvd_left (by decide : 5∣30)).symm).symm
  obtain ⟨e,he⟩ := smooth_common_power a b c
  obtain ⟨t,qt,⟨i,hi⟩,k,hk⟩ := mixed_multiplier big base he odd h₁ h₂
  exact quotient_irreducible_at pred (big.trans (dvd_mul_right n m))
    ((h 11 (by decide) (by decide) (by decide) (by decide)).mul_right h11)
    ((h 31 (by decide) (by decide) (by decide) (by decide)).mul_right h31) qt hi hk

/-- The odd cofactor can have arbitrarily many prime divisors, with arbitrary
exponents. Squarefreeness and a fixed set of allowed primes are unnecessary. -/
theorem fourth_three_mod_four_cofactor {a b c m : ℕ} (ha : 11≤a) (mp : 0 < m)
    (h30 : Nat.Coprime 30 m) (h11 : Nat.Coprime 11 m) (h31 : Nat.Coprime 31 m)
    (cl : ∀ p : ℕ,p.Prime → p∣m → p%4=3) : Good (30*smoothPart a b c*m-1) := by
  obtain ⟨D,odd,left,right⟩ := two_odd_returns mp cl h11 h31
  exact fourth_odd_return_cofactor ha mp h30 h11 h31 odd
    (extend_return left ⟨8,by ring⟩) right

#print axioms fourth_odd_return_cofactor
#print axioms fourth_three_mod_four_cofactor
end CunninghamChain.CyclicJones
