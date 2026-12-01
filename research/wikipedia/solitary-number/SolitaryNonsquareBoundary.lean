import SolitaryPrimePowerEvents
import SolitaryUnitaryStability
import Mathlib.NumberTheory.FactorisationProperties

/-! A family of odd nonsquares approaching 9/5 from below at bounded prime support. -/
open Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

theorem nonsquare_family (e : ℕ) :
    let n := 5*3^e
    Odd n ∧ ¬IsSquare n ∧ n.primeFactors.card ≤ 2 ∧
      5*σ 1 n+15=9*n := by
  have c : Nat.Coprime 5 (3^e) := (by decide : Nat.Coprime 5 3).pow_right e
  have nz : (3 : ℕ)^e ≠ 0 := by positivity
  let n : ℕ := 5*3^e
  have val : n.factorization 5=1 := by
    dsimp [n]
    rw [Nat.factorization_mul (by decide) nz,Finsupp.add_apply,Nat.factorization_pow]
    simp [Nat.Prime.factorization (by decide : Nat.Prime 5),Nat.Prime.factorization (by decide : Nat.Prime 3)]
  have sum3 := geom_sum_mul_of_one_le (by decide : 1 ≤ (3 : ℕ)) (e+1)
  have sig5 : σ 1 5=6 := by
    rw [ArithmeticFunction.sigma_one_apply,show Nat.divisors 5={1,5} by decide]
    decide
  refine ⟨(by decide : Odd (5 : ℕ)).mul ((by decide : Odd (3 : ℕ)).pow),?_,?_,?_⟩
  · rintro ⟨u,hu⟩
    change n=u*u at hu
    have up : u ≠ 0 := by intro h; simp [n,h] at hu
    rw [hu,Nat.factorization_mul up up,Finsupp.add_apply] at val
    omega
  · change n.primeFactors.card ≤ 2
    have sub : n.primeFactors ⊆ {3,5} := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have dvd := Nat.dvd_of_mem_primeFactors hp
      rcases pp.dvd_mul.mp dvd with h|h
      · simp [(Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 5)).mp h]
      · simp [(Nat.prime_dvd_prime_iff_eq pp (by decide : Nat.Prime 3)).mp (pp.dvd_of_dvd_pow h)]
    exact (card_le_card sub).trans (by decide)
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime c,sig5,
      ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3)]
    rw [pow_succ] at sum3
    omega

theorem boundary_value (e : ℕ) :
    (5*3^e : ℕ).abundancyIndex = 9/5-3/(5*3^e : ℕ) := by
  let n := 5*3^e
  have pos : 0 < n := by dsimp [n]; positivity
  have eq := (nonsquare_family e).2.2.2
  change 5*σ 1 n+15=9*n at eq
  have rat : (5 : ℚ)*(σ 1 n : ℚ)+15=9*(n : ℚ) := by exact_mod_cast eq
  change n.abundancyIndex=9/5-3/(n : ℚ)
  have nz : (n : ℚ) ≠ 0 := by exact_mod_cast pos.ne'
  apply mul_right_cancel₀ nz
  rw [abundancy_ratio pos,sub_mul,div_mul_cancel₀ _ nz]
  linarith

theorem approach_from_below (δ : ℚ) (hd : 0 < δ) :
    ∃ n : ℕ, Odd n ∧ ¬IsSquare n ∧ n.primeFactors.card ≤ 2 ∧
      9/5-δ < n.abundancyIndex ∧ n.abundancyIndex < 9/5 := by
  obtain ⟨e,he⟩ := exists_nat_gt (3/δ)
  have exp : e < 3^e := Nat.lt_pow_self (by decide)
  have big : e < 5*3^e := by omega
  have pos : (0 : ℚ) < ((5*3^e : ℕ) : ℚ) := by positivity
  have b : 3/δ < ((5*3^e : ℕ) : ℚ) := he.trans (by exact_mod_cast big)
  have upper : (3 : ℚ)/((5*3^e : ℕ) : ℚ) < δ := by
    apply (div_lt_iff₀ pos).mpr
    simpa only [mul_comm δ] using (div_lt_iff₀ hd).mp b
  have small : (0 : ℚ) < 3/((5*3^e : ℕ) : ℚ) := div_pos (by decide) pos
  obtain ⟨odd,sq,k,_⟩ := nonsquare_family e
  refine ⟨_,odd,sq,k,?_⟩
  rw [boundary_value]
  constructor <;> linarith

#print axioms SolitaryNumber.ClubHeight.boundary_value
#print axioms SolitaryNumber.ClubHeight.approach_from_below
#print axioms SolitaryNumber.ClubHeight.nonsquare_family
end SolitaryNumber.ClubHeight
