import HosoyaRoundedCompanion
import Mathlib.NumberTheory.Primorial

/-! Sharpness of the logarithmic cutoff with the prescribed rounded successor. -/
namespace Arxiv.«2211.10788».CompanionPrimeTests

private theorem crossing {M : ℕ} (pos : 0<M) :
    ∃ n, M≤lucasFibonacciSum n ∧ lucasFibonacciSum n≤4*M := by
  have crosses : ∃ n, M≤lucasFibonacciSum n := ⟨M,upper_strict.id_le _⟩
  let n := Nat.find crosses
  refine ⟨n,Nat.find_spec crosses,?_⟩
  cases hn : n with
  | zero => simpa [lucas_fibonacci_sum_zero] using (show 1≤4*M by omega)
  | succ k =>
    have prior : lucasFibonacciSum k≤M := le_of_lt (lt_of_not_ge (Nat.find_min crosses (by change k<n;omega)))
    exact (successor_le k).trans (Nat.mul_le_mul_left _ prior)

private theorem scaled_norm (h n : ℕ) :
    norm (h*lucasFibonacciSum n) (h*lucasFibonacciSum (n+1))=(h:ℤ)^2*(11*(-1)^n) := by
  rw [←upper_norm]
  simp only [norm,Nat.cast_mul]
  ring

theorem false_rounded_value (M : ℕ) (pos : 0<M) :
    ∃ a : ℕ, 23*(M+1)^2≤a ∧ a≤92*(M+1)^2 ∧ (¬∃ k, lucasFibonacciSum k=a) ∧
      ∀ p, p∣M → hit p a (companion a) := by
  let h := M+1
  obtain ⟨n,large,small⟩ := crossing (M:=23*h) (by dsimp [h];positivity)
  let a := h*lucasFibonacciSum n
  have round := scaled_rounded (h:=h) (n:=n) (by dsimp [h];omega) large
  have limits := And.intro (Nat.mul_le_mul_left h large) (Nat.mul_le_mul_left h small)
  refine ⟨a,by change 23*h^2≤h*lucasFibonacciSum n;nlinarith only [limits.1],
    by change h*lucasFibonacciSum n≤92*h^2;nlinarith only [limits.2],?_,?_⟩
  · rintro ⟨k,ek⟩
    have next := companion_upper k
    rw [ek] at next
    change companion (h*lucasFibonacciSum n)=_ at next
    rw [round] at next
    have actual := upper_norm k
    rw [ek,←next] at actual
    change norm (h*lucasFibonacciSum n) _=_ at actual
    rw [scaled_norm] at actual
    have h1 : (2:ℤ)≤h := by exact_mod_cast (show 2≤h by dsimp [h];omega)
    have h2 : (4:ℤ)≤(h:ℤ)^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (show 0≤(h:ℤ)+2 by omega)]
    rcases Nat.even_or_odd k with hk|hk <;> rcases Nat.even_or_odd n with hn|hn <;>
      rw [hk.neg_one_pow,hn.neg_one_pow] at actual <;> nlinarith only [actual,h2]
  · intro p div
    refine ⟨n,?_,?_⟩
    · simp [a,h,(ZMod.natCast_eq_zero_iff M p).mpr div]
    · change _=((companion (h*lucasFibonacciSum n):ℕ):ZMod p)
      rw [round]
      simp [h,(ZMod.natCast_eq_zero_iff M p).mpr div]

theorem logarithmic_obstruction (B : ℕ) :
    ∃ a : ℕ, a≤368*16^B ∧ (¬∃ k, lucasFibonacciSum k=a) ∧
      ∀ p≤B, p.Prime → hit p a (companion a) := by
  obtain ⟨a,_,cap,miss,localHit⟩ := false_rounded_value _ (primorial_pos B)
  have b := primorial_le_four_pow B
  have dbl : primorial B+1≤2*4^B := by have := Nat.one_le_pow B 4 (by decide);omega
  have lim := Nat.pow_le_pow_left dbl 2
  rw [mul_pow,←pow_mul,Nat.mul_comm B 2,pow_mul] at lim
  change (primorial B+1)^2≤4*16^B at lim
  refine ⟨a,cap.trans (by nlinarith only [lim]),miss,?_⟩
  intro p le pr
  apply localHit
  rw [primorial_eq_prod_primesLE]
  exact Finset.dvd_prod_of_mem (fun q : ℕ => q) (Nat.mem_primesLE.mpr ⟨le,pr⟩)

#print axioms false_rounded_value
#print axioms logarithmic_obstruction
end Arxiv.«2211.10788».CompanionPrimeTests
