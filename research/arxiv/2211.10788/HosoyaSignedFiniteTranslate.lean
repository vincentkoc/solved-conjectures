import HosoyaPrimeAtomObstruction

/-! Replace any signed translate by a forward translate on a finite return modulus. -/
namespace Arxiv.«2211.10788».SignedPrimeTails
open ShiftedGcdLaw

def translatedSeed (A : ℕ) (c : ℤ) := (c%(A:ℤ)).toNat

def translatedOffset (A : ℕ) (c : ℤ) (b d : ℕ) := b+d*(A-translatedSeed A c)

def signedValue (c : ℤ) (b d p : ℕ) := ((p:ℤ)+c).natAbs.gcd (lucasFibonacciSum (b+d*p))

private theorem residue {A : ℕ} (ap : 0<A) (c : ℤ) :
    translatedSeed A c≤A ∧ c ≡ translatedSeed A c [ZMOD (A:ℤ)] := by
  have pos : (0:ℤ)<A := by exact_mod_cast ap
  have nn := Int.emod_nonneg c pos.ne'
  have lt := Int.emod_lt_of_pos c pos
  have h : (translatedSeed A c:ℤ)=c%A := Int.toNat_of_nonneg nn
  exact ⟨by omega,by rw [h];simp [Int.ModEq]⟩

theorem translate_divisors {A v : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (dv : v∣A)
    (c : ℤ) (b d p : ℕ) :
    (v∣((p:ℤ)+c).natAbs ↔ v∣p+translatedSeed A c) ∧
    (v∣lucasFibonacciSum (b+d*p) ↔
      v∣lucasFibonacciSum (translatedOffset A c b d+d*(p+translatedSeed A c))) := by
  obtain ⟨lt,eq⟩ := residue ap c
  have m : (v:ℤ)∣(A:ℤ) := by exact_mod_cast dv
  have z := ((eq.of_dvd m).add_left (p:ℤ)).dvd_iff
  have i : translatedOffset A c b d+d*(p+translatedSeed A c)=b+d*p+d*A := by
    unfold translatedOffset
    have e := Nat.sub_add_cancel lt
    calc
      _ = b+d*p+d*((A-translatedSeed A c)+translatedSeed A c) := by ring
      _ = _ := by rw [e]
  constructor
  · simpa only [←Nat.cast_add,Int.natCast_dvd,Int.natAbs_natCast] using z
  · rw [i,lucasFibonacciSum_dvd_shift_iff (dv.trans (ret.trans (Nat.fib_dvd _ _ (dvd_mul_left A d))))]

theorem clipped_translate {A : ℕ} (ap : 0<A) (ret : A∣Nat.fib A) (c : ℤ) (b d p : ℕ) :
    A.gcd (signedValue c b d p)=clipped A (translatedSeed A c) (translatedOffset A c b d) d p := by
  have iff (v : ℕ) : v∣A.gcd (signedValue c b d p) ↔
      v∣clipped A (translatedSeed A c) (translatedOffset A c b d) d p := by
    simp only [signedValue,clipped,value,Nat.dvd_gcd_iff]
    apply and_congr_right
    intro dv
    exact and_congr (translate_divisors ap ret dv c b d p).1 (translate_divisors ap ret dv c b d p).2
  exact Nat.dvd_antisymm ((iff _).mp dvd_rfl) ((iff _).mpr dvd_rfl)

#print axioms translate_divisors
#print axioms clipped_translate
end Arxiv.«2211.10788».SignedPrimeTails
