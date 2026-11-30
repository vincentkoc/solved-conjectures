import NearSquareStrideCorrection
import NearSquareDensityBound

/-! # Fixed square divisors and positive density -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

/-- If p divides the stride, divisibility at the first two inputs forces a fixed square divisor. -/
theorem two_bad_implies_fixed {p d a : ℕ} (hp : p.Prime) (hpd : p ∣ d)
    (ha : p^2 ∣ a^2+1) (hb : p^2 ∣ (d+a)^2+1) : p^2 ∣ d := by
  let : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (show p ∣ p^2 by exact dvd_pow_self p (by decide)) (ZMod p)
  have h1 : (a:ZMod (p^2))^2+1=0 := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have h2 : ((d:ZMod (p^2))+(a:ZMod (p^2)))^2+1=0 := by
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_one] using (ZMod.natCast_eq_zero_iff _ _).mpr hb
  have he : p ≠ 2 := by
    intro he
    subst p
    exact (by decide : ∀ z : ZMod 4, z^2+1 ≠ 0) _ h1
  rcases roots_opposite hp he _ _ h1 h2 with h|h
  · exact (ZMod.natCast_eq_zero_iff _ _).mp (by linear_combination h)
  · have hd0 := (ZMod.natCast_eq_zero_iff d p).mpr hpd
    have h' := congrArg f h
    simp only [map_add,map_natCast,map_neg,hd0,zero_add] at h'
    have htwo : (2:ZMod p) ≠ 0 := fun hz => he ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    have haz : (2:ZMod p)*(a:ZMod p)=0 := by linear_combination h'
    have hn := (mul_eq_zero.mp haz).resolve_left htwo
    have hbad := congrArg f h1
    simp [hn] at hbad

theorem fixed_divides_all {p d a : ℕ} (hd : p^2 ∣ d) (ha : p^2 ∣ a^2+1) (n : ℕ) :
    p^2 ∣ value d a n := by
  have ha' := (ZMod.natCast_eq_zero_iff _ _).mpr ha
  have hd' := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  simp only [value,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_mul,hd',zero_mul,zero_add]
  simpa using ha'

theorem local_pos_iff {d a : ℕ} (p : Nat.Primes) (hpd : (p:ℕ) ∣ d) :
    0 < localMass d a p ↔ ¬ ((p:ℕ)^2 ∣ d ∧ (p:ℕ)^2 ∣ a^2+1) := by
  let : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩
  have hp : (0:ℝ)<p := by exact_mod_cast p.prop.pos
  rw [localMass,div_pos_iff_of_pos_right (by positivity),Nat.cast_pos,Finset.card_pos]
  constructor
  · rintro ⟨z,hz⟩ ⟨hd,ha⟩
    have hcast : (z.val : ZMod ((p:ℕ)^2)) ∈ goodResidues d a p := by simpa using hz
    exact (mem_goodResidues d a _ _).mp hcast (fixed_divides_all hd ha _)
  · intro h
    by_cases ha : (p:ℕ)^2 ∣ a^2+1
    · have hb : ¬(p:ℕ)^2 ∣ (d+a)^2+1 := fun hz => h ⟨two_bad_implies_fixed p.prop hpd ha hz,ha⟩
      exact ⟨(1:ℕ),(mem_goodResidues d a 1 p).mpr (by simpa [value] using hb)⟩
    · exact ⟨(0:ℕ),(mem_goodResidues d a 0 p).mpr (by simpa [value] using ha)⟩

theorem density_pos_iff {d : ℕ} (hd : 0<d) (a : ℕ) :
    0 < density d a ↔ ∀ p : ℕ, p.Prime → ¬(p^2 ∣ d ∧ p^2 ∣ a^2+1) := by
  rw [progression_correction hd a,div_pos_iff_of_pos_right (ordinary_finite_pos _),
    mul_pos_iff_of_pos_left (ordinary_lower.trans' (by norm_num : (0:ℝ)<8/9))]
  constructor
  · intro h p hp ⟨hd2,ha⟩
    have hpd : p ∣ d := (dvd_pow_self p (by decide : 2≠0)).trans hd2
    let q : Nat.Primes := ⟨p,hp⟩
    have hmem := (mem_stridePrimes hd q).mpr hpd
    have hu : localMass d a q = 0 := le_antisymm
      (le_of_not_gt fun hz => (local_pos_iff q hpd).mp hz ⟨hd2,ha⟩) (localMass_bounds _ _ _).1
    have hpz : mass d a (stridePrimes d) = 0 := Finset.prod_eq_zero hmem hu
    linarith
  · intro h
    exact Finset.prod_pos fun p hp => (local_pos_iff p ((mem_stridePrimes hd p).mp hp)).mpr (h p p.prop)

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.two_bad_implies_fixed
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.fixed_divides_all
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.local_pos_iff
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.density_pos_iff
