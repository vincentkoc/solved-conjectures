import HosoyaCoindexRankTest
import HosoyaInertSieveTail

/-! A missing prime divisor has a primary obstruction supported on its
Fibonacci coindex. The inert finite sieve therefore only loses primes
whose coindex has an odd prime factor outside the sieve. -/
namespace Arxiv.«2211.10788».HosoyaGlobalRank
open DicksonDivisors PrimaryObstructions OddHosoyaAction.Inert Polynomial
noncomputable section

theorem support_iff_coindex_tests {p : ℕ} [Fact p.Prime] (big : 11<p) :
    (∃ n, p∣lucasFibonacciSum n) ↔ ∀ q : Nat.Primes, q.val∣coindex p →
    ∀ e : ℕ, 0<e → q.val^e∣coindex p → ¬fails (q.val^e) p := by
  refine ⟨fun hit q _ e pos _ => (prime_power_support big).mp hit q e pos,?_⟩
  intro tests
  let t : ZMod p := 27/11
  have nz {a : ℕ} (pos : 0<a) (lt : a<p) : (a:ZMod p)≠0 :=
    fun h => Nat.not_dvd_of_pos_of_lt pos lt ((ZMod.natCast_eq_zero_iff a p).mp h)
  have n5 : (5:ZMod p)≠0 := nz (by decide : 0<5) (by omega : 5<p)
  have n7 : (7:ZMod p)≠0 := nz (by decide : 0<7) (by omega : 7<p)
  have n11 : (11:ZMod p)≠0 := nz (by decide : 0<11) big
  have pos : t≠2 := by intro h; dsimp [t] at h; apply n5; field_simp [n11] at h; linear_combination h
  have neg : t≠ -2 := by intro h; dsimp [t] at h; apply pow_ne_zero 2 n7; field_simp [n11] at h; linear_combination h
  have pass (k : ℕ) : k∣coindex p → (∃ x : ZMod p, D k x= -3) → ∃ y, D k y=t := by
    induction k using Nat.recOnPrimeCoprime with
    | zero =>
      intro d
      have eq : coindex p=0 := zero_dvd_iff.mp d
      have := coindex_positive big
      omega
    | prime_pow q e pr =>
      intro d src
      by_cases z : e=0
      · exact ⟨t,by simp [z,D,dickson_one]⟩
      by_contra no
      have pos := Nat.pos_of_ne_zero z
      apply tests ⟨q,pr⟩ ((dvd_pow_self q z).trans d) e pos d
      refine ⟨src,?_⟩
      rintro ⟨y,h⟩
      exact no ⟨y,(eq_div_iff n11).mpr (by simpa only [mul_comm] using h)⟩
    | coprime a b _ _ cop ia ib =>
      rintro d ⟨x,h⟩
      have ha := ia ((dvd_mul_right a b).trans d) ⟨D b x,by rwa [←compose]⟩
      have hb := ib ((dvd_mul_left b a).trans d) ⟨D a x,by rwa [←compose,Nat.mul_comm]⟩
      exact coprime_preimages cop pos neg ha hb
  apply (coindex_divisor_iff (by omega) (by omega)).mpr
  obtain ⟨y,hy⟩ := pass _ dvd_rfl (coindex_torus_data (p:=p) (by omega) (by omega) (by omega)).2.1
  exact ⟨y,by rw [hy]; dsimp [t]; field_simp⟩

theorem escaped_factor {p : ℕ} [pr : Fact p.Prime] (big : 11<p)
    {s : Finset Nat.Primes} (esc : escape s p) : ∃ q : Nat.Primes,
    q∉s ∧ Odd q.val ∧ rankTest q.val p := by
  have miss := (sifted_partition s pr.out esc.1).mpr esc
  by_contra! no
  apply miss
  apply (support_iff_coindex_tests big).mpr
  intro q qd e pos _ bad
  rcases q.property.eq_two_or_odd with two|odd
  · have dyadic : ∃ e, 0<e ∧ fails (2^e) p := ⟨e,pos,two ▸ bad⟩
    exact esc.1.1.2 ((dyadic_failure_iff big esc.1.1.1).mp dyadic)
  · have inside : q∈s := by
      by_contra outside
      exact no q outside (Nat.odd_iff.mpr odd) ((coindex_factor_iff big q.val).mp qd)
    exact esc.1.2 ⟨q,inside,e,pos,bad⟩

#print axioms support_iff_coindex_tests
#print axioms escaped_factor
end
end Arxiv.«2211.10788».HosoyaGlobalRank
