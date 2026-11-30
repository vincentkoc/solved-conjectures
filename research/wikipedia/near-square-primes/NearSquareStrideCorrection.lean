import NearSquareEulerFactors

/-! # The finite correction to the Euler product in each progression -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

def stridePrimes (d : ℕ) : Finset Nat.Primes := (cutoff d).filter (fun p : Nat.Primes => (p:ℕ) ∣ d)

theorem mem_stridePrimes {d : ℕ} (hd : 0<d) (p : Nat.Primes) :
    p ∈ stridePrimes d ↔ (p:ℕ) ∣ d := by
  simp only [stridePrimes,mem_filter,mem_cutoff,and_iff_right_iff_imp]
  exact fun h => Nat.le_of_dvd hd h

theorem ordinaryFactor_pos (p : Nat.Primes) : 0 < ordinaryFactor p := by
  have hp : (2:ℝ) ≤ p := by exact_mod_cast p.prop.two_le
  unfold ordinaryFactor
  split_ifs
  · apply sub_pos.mpr
    apply (div_lt_one (by positivity)).mpr
    nlinarith
  · simp

theorem ordinary_finite_pos (P : Finset Nat.Primes) : 0 < mass 1 0 P := by
  apply Finset.prod_pos
  intro p _
  rw [mass_coprime 0 p p.prop.not_dvd_one]
  exact ordinaryFactor_pos _

theorem corrected_finite {d : ℕ} (hd : 0<d) (a : ℕ) {K : ℕ} (hK : d≤K) :
    mass d a (cutoff K) * mass 1 0 (stridePrimes d) =
    mass 1 0 (cutoff K) * mass d a (stridePrimes d) := by
  have hs : stridePrimes d ⊆ cutoff K := fun p hp =>
    (mem_cutoff K p).mpr ((Nat.le_of_dvd hd ((mem_stridePrimes hd p).mp hp)).trans hK)
  have h1 := Finset.prod_sdiff hs (f := localMass d a)
  have h2 := Finset.prod_sdiff hs (f := localMass 1 0)
  have hsame : mass d a (cutoff K \ stridePrimes d) = mass 1 0 (cutoff K \ stridePrimes d) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hnd : ¬ (p:ℕ) ∣ d := fun h => (mem_sdiff.mp hp).2 ((mem_stridePrimes hd _).mpr h)
    rw [mass_coprime a p hnd,mass_coprime 0 p p.prop.not_dvd_one]
  change mass d a _ * mass d a (stridePrimes d) = mass d a _ at h1
  change mass 1 0 _ * mass 1 0 (stridePrimes d) = mass 1 0 _ at h2
  rw [← h1,← h2,hsame]
  ring

theorem progression_correction {d : ℕ} (hd : 0<d) (a : ℕ) :
    density d a = eulerDensity * mass d a (stridePrimes d) / mass 1 0 (stridePrimes d) := by
  apply (eq_div_iff (ordinary_finite_pos _).ne').mpr
  rw [← ordinary_mass]
  apply tendsto_nhds_unique ((mass_limit d a).mul_const (mass 1 0 (stridePrimes d)))
  apply ((mass_limit 1 0).mul_const (mass d a (stridePrimes d))).congr'
  filter_upwards [eventually_ge_atTop d] with K hK
  exact (corrected_finite hd a hK).symm

/-- A prime dividing the stride removes no classes if it already misses the residue value. -/
theorem mass_of_stride_prime {d a : ℕ} (p : Nat.Primes) (hpd : (p:ℕ) ∣ d)
    (ha : ¬ (p:ℕ) ∣ a^2+1) : localMass d a p = 1 := by
  let : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩
  let f := ZMod.castHom (show (p:ℕ) ∣ (p:ℕ)^2 by exact dvd_pow_self _ (by decide)) (ZMod (p:ℕ))
  have hd0 := (ZMod.natCast_eq_zero_iff d (p:ℕ)).mpr hpd
  have hset : goodResidues d a p = univ := by
    apply Finset.eq_univ_of_forall
    intro x
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    intro hz
    have h := congrArg f hz
    simp only [map_add,map_mul,map_pow,map_natCast,map_one,map_zero,hd0,zero_mul,zero_add] at h
    exact ha ((ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact h))
  have hpos : (p:ℝ) ≠ 0 := by exact_mod_cast p.prop.ne_zero
  simp [localMass,hset,ZMod.card,hpos]

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mem_stridePrimes
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.ordinaryFactor_pos
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.ordinary_finite_pos
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.corrected_finite
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.progression_correction
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.mass_of_stride_prime
