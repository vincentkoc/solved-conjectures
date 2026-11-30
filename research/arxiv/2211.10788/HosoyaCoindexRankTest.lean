import HosoyaDicksonPrimeSupport

/-! A Fibonacci congruence detects a prime or composite divisor of the
torus coindex without choosing a split-field coordinate. -/
namespace Arxiv.«2211.10788».HosoyaGlobalRank
open DicksonDivisors
noncomputable section

def rankTest (q p : ℕ) : Prop :=
  (q∣p-1 ∧ p∣Nat.fib ((p-1)/q)) ∨ (q∣p+1 ∧ p∣Nat.fib ((p+1)/q))

theorem coindex_factor_iff {p : ℕ} [Fact p.Prime] (large : 11<p) (q : ℕ) :
    q∣coindex p ↔ rankTest q p := by
  let z := fibonacciStepRank p 1
  have rd (n : ℕ) : z∣n ↔ p∣Nat.fib n := by
    simpa [z] using fibonacciStepRank_dvd_iff p 1 n
  have only : ¬(z∣p-1 ∧ z∣p+1) := by
    rintro ⟨a,b⟩
    have sz := Nat.dvd_sub b a
    rw [show p+1-(p-1)=2 by omega] at sz
    have eq := (rd 2).mp sz
    have one : p∣1 := by simpa using eq
    have := Nat.dvd_one.mp one
    omega
  have factor (m : ℕ) : (q∣m ∧ p∣Nat.fib (m/q)) ↔ z*q∣m := by
    rw [←rd]
    constructor
    · rintro ⟨qd,zd⟩
      simpa only [mul_comm] using (Nat.dvd_div_iff_mul_dvd qd).mp zd
    · intro d
      have qd : q∣m := (dvd_mul_left q z).trans d
      exact ⟨qd,(Nat.dvd_div_iff_mul_dvd qd).mpr (by rwa [mul_comm])⟩
  have tor := (coindex_torus_data (p:=p) (by omega) (by omega) (by omega)).1
  change z∣(if z∣p-1 then p-1 else p+1) at tor
  change q∣(if z∣p-1 then p-1 else p+1)/z ↔ _
  rw [Nat.dvd_div_iff_mul_dvd tor,rankTest,factor,factor]
  by_cases minus : z∣p-1
  · rw [if_pos minus]
    exact ⟨Or.inl,fun h => h.elim id fun pos => (only ⟨minus,(dvd_mul_right z q).trans pos⟩).elim⟩
  · rw [if_neg minus]
    exact ⟨Or.inr,fun h => h.elim (fun neg => (minus ((dvd_mul_right z q).trans neg)).elim) id⟩

theorem coindex_positive {p : ℕ} [Fact p.Prime] (large : 11<p) : 0<coindex p := by
  obtain ⟨x,hx⟩ := (coindex_torus_data (p:=p) (by omega) (by omega) (by omega)).2.1
  by_contra! h
  rw [Nat.eq_zero_of_le_zero h] at hx
  have eq : (2:ZMod p)= -3 := by norm_num [D,Polynomial.dickson_zero] at hx; exact hx
  have five : (5:ZMod p)=0 := by linear_combination eq
  exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 5<p) ((ZMod.natCast_eq_zero_iff 5 p).mp five)

#print axioms coindex_factor_iff
#print axioms coindex_positive
end
end Arxiv.«2211.10788».HosoyaGlobalRank
