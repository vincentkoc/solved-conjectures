import FormalConjectures.Wikipedia.PierpontPrime

/-! A new prime factor after a simultaneous periodic shift of the exponent pair. -/
namespace PierpontPrime.FactorWindows

def value (a b : ℕ) : ℕ := 2^a * 3^b + 1

theorem source_type : (type_of% @PierpontPrime.infinitely_many_pierpont_primes) =
    ({p : ℕ | p.Prime ∧ ∃ a b : ℕ, p = value a b}.Infinite) := rfl

theorem fresh_factor {x y B : ℕ} (pos : 0 < x) (larger : x < y)
    (h : y ≡ x [MOD x*B]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ y ∧ ¬ p ∣ B ∧ x ∣ y := by
  have d : x ∣ y := (h.dvd_iff (dvd_mul_right x B)).mpr dvd_rfl
  obtain ⟨v,rfl⟩ := d
  have gt : 1 < v := by
    by_contra! le
    have := Nat.mul_le_mul_left x le
    omega
  have cong : v ≡ 1 [MOD B] := Nat.ModEq.mul_left_cancel' pos.ne' (by simpa using h)
  let p := v.minFac
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have dv : p ∣ v := Nat.minFac_dvd v
  refine ⟨p,pr,dvd_mul_of_dvd_right dv x,?_,dvd_mul_right x v⟩
  intro pb
  exact pr.not_dvd_one ((cong.dvd_iff pb).mp dv)

theorem shifted_value {m t a b : ℕ} (cop : Nat.Coprime 6 m) (per : m.totient ∣ t) :
    value (a+t) (b+t) ≡ value a b [MOD m] := by
  obtain ⟨k,rfl⟩ := per
  have e := (Nat.ModEq.pow_totient cop).pow k
  rw [← pow_mul,one_pow] at e
  have w := (e.mul_left (2^a*3^b)).add_right 1
  simpa only [value,pow_add,show 6 = 2*3 by decide,mul_pow,mul_one,
    Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using w

#print axioms PierpontPrime.FactorWindows.source_type
#print axioms PierpontPrime.FactorWindows.fresh_factor
#print axioms PierpontPrime.FactorWindows.shifted_value

end PierpontPrime.FactorWindows
