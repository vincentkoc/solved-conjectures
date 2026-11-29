import HosoyaInertCoprimePreimages
import HosoyaInertDyadicTorus

/-! Prime-power certificates for the Hosoya divisor support and their inert specialization. -/
namespace Arxiv.«2211.10788».PrimaryObstructions
open DicksonDivisors Polynomial
open scoped Classical
noncomputable section

private theorem cast_nonzero {p k : ℕ} (pos : 0<k) (lt : k<p) : (k:ZMod p)≠0 :=
  fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff k p).mp h)

/-- For observation primes above eleven a missing divisor always has a prime-power certificate. -/
theorem prime_power_support {p : ℕ} [Fact p.Prime] (hp : 11<p) :
    (∃ n, p∣lucasFibonacciSum n) ↔ ∀ l : Nat.Primes, ∀ e, 0<e → ¬fails (l.val^e) p := by
  constructor
  · intro hit l e _ bad
    obtain ⟨n,h⟩ := hit
    exact (fails_excludes Fact.out bad).1 n h
  · intro tests
    apply (preimage_tests_iff p).mp
    let t : ZMod p := 27/11
    have n5 : (5:ZMod p)≠0 := cast_nonzero (k:=5) (by decide) (by omega : 5<p)
    have n7 : (7:ZMod p)≠0 := cast_nonzero (k:=7) (by decide) (by omega : 7<p)
    have n11 : (11:ZMod p)≠0 := cast_nonzero (by decide : 0<11) hp
    have pos : t≠2 := by intro h; dsimp [t] at h; apply n5; field_simp [n11] at h; linear_combination h
    have neg : t≠ -2 := by intro h; dsimp [t] at h; apply pow_ne_zero 2 n7; field_simp [n11] at h; linear_combination h
    have pass (k : ℕ) : (∃ x : ZMod p, D k x= -3) → ∃ y, D k y=t := by
      induction k using Nat.recOnPrimeCoprime with
      | zero =>
        rintro ⟨x,h⟩
        have e : (2:ZMod p)= -3 := by norm_num [D,dickson_zero] at h; exact h
        exact (n5 (by linear_combination e)).elim
      | prime_pow l e pl =>
        intro src
        by_cases zz : e=0
        · exact ⟨t,by simp [zz,D,dickson_one]⟩
        by_contra no
        apply tests ⟨l,pl⟩ e (Nat.pos_of_ne_zero zz)
        refine ⟨src,?_⟩
        rintro ⟨y,h⟩
        exact no ⟨y,(eq_div_iff n11).mpr (by simpa only [mul_comm] using h)⟩
      | coprime a b _ _ cop ia ib =>
        rintro ⟨x,h⟩
        have ha := ia ⟨D b x,by rwa [←compose]⟩
        have hb := ib ⟨D a x,by rwa [←compose,Nat.mul_comm]⟩
        exact coprime_preimages cop pos neg ha hb
    intro k h
    obtain ⟨y,hy⟩ := pass k h
    exact ⟨y,by rw [hy]; dsimp [t]; field_simp⟩

/-- On the inert coset all missing primes surviving the initial quadratic test are
detected by an odd prime power. -/
theorem inert_support {p : ℕ} [Fact p.Prime] (hp : 11<p) (inert : ¬IsSquare (5:ZMod p)) :
    (∃ n, p∣lucasFibonacciSum n) ↔ ¬JointExclusion.quadraticObstruction p ∧
      ∀ l : Nat.Primes, Odd l.val → ∀ e, 0<e → ¬fails (l.val^e) p := by
  rw [prime_power_support hp]
  constructor
  · intro all
    refine ⟨fun bad => ?_,fun l _ => all l⟩
    obtain ⟨e,he,h⟩ := (OddHosoyaAction.Inert.dyadic_failure_iff hp inert).mpr bad
    exact all ⟨2,Nat.prime_two⟩ e he h
  · rintro ⟨no,tests⟩ l e he bad
    rcases l.property.eq_two_or_odd with even|odd
    · rw [even] at bad
      exact no ((OddHosoyaAction.Inert.dyadic_failure_iff hp inert).mp ⟨e,he,bad⟩)
    · exact tests l (Nat.odd_iff.mpr odd) e he bad

#print axioms prime_power_support
#print axioms inert_support
end
end Arxiv.«2211.10788».PrimaryObstructions
