import NearSquareFixedDivisors

/-! # Squarefree candidates for near-square primes after every fixed small-prime sieve -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

theorem multiples_density {d : ℕ} (hd : 0<d) :
    density d 0 = eulerDensity / mass 1 0 (stridePrimes d) := by
  rw [progression_correction hd]
  have h : mass d 0 (stridePrimes d) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    exact mass_of_stride_prime p ((mem_stridePrimes hd p).mp hp) (by simpa using p.prop.not_dvd_one)
  rw [h,mul_one]

theorem multiples_lower {d : ℕ} (hd : 0<d) : (8/9:ℝ) < density d 0 := by
  rw [multiples_density hd]
  apply lt_of_lt_of_le ordinary_lower
  apply (le_div_iff₀ (ordinary_finite_pos _)).mpr
  have h : mass 1 0 (stridePrimes d) ≤ 1 :=
    Finset.prod_le_one (fun p _ => (localMass_bounds _ _ p).1) (fun p _ => (localMass_bounds _ _ p).2)
  simpa using mul_le_mul_of_nonneg_left h (ordinary_lower.trans' (by norm_num : (0:ℝ)<8/9)).le

theorem infinite_good_of_positive {d a : ℕ} (hd : 0<d) (h : 0<density d a) :
    {n : ℕ | Squarefree (value d a n)}.Infinite := by
  intro hfin
  have hle (N : ℕ) : (exactSet d a N).card ≤ hfin.toFinset.card := by
    apply Finset.card_le_card
    intro n hn
    exact hfin.mem_toFinset.mpr (mem_filter.mp hn).2
  have hlim : Tendsto (fun n : ℕ => ((exactSet d a n).card:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => by positivity) (fun n => ?_)
      ((tendsto_const_nhds (x := (hfin.toFinset.card:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact_mod_cast hle n
  exact h.ne' (tendsto_nhds_unique (progression_density hd a) hlim)

def rough (K n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n^2+1 → K < p

theorem rough_multiples (K n : ℕ) : rough K ((max K 2).factorial*n) := by
  intro p hp hdiv
  by_contra! hle
  have hpd := Nat.dvd_factorial hp.pos (hle.trans (le_max_left K 2))
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  let : Fact p.Prime := ⟨hp⟩
  have hq := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
  simp [Nat.cast_add,Nat.cast_pow,Nat.cast_mul,hq] at hz

theorem infinite_rough_squarefree (K : ℕ) :
    {n : ℕ | Even n ∧ Squarefree (n^2+1) ∧ rough K n}.Infinite := by
  let d := (max K 2).factorial
  have hd : 0<d := Nat.factorial_pos _
  have hpos := (multiples_lower hd).trans' (by norm_num : (0:ℝ)<8/9)
  have hinf := infinite_good_of_positive hd hpos
  have hi : Function.Injective ((d*·) : ℕ → ℕ) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hd h
  apply (hinf.image hi.injOn).mono
  rintro n ⟨m,hm,rfl⟩
  have he : 2 ∣ d := Nat.dvd_factorial (by decide) (le_max_right K 2)
  exact ⟨even_iff_two_dvd.mpr (he.trans (dvd_mul_right d m)),by simpa [value] using hm,rough_multiples K m⟩

theorem original_even_density :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => Squarefree ((2*n)^2+1))).card:ℝ)/N)
      atTop (𝓝 eulerDensity) := by
  rw [← even_odd_mass 0]
  apply (progression_density (d := 2) (by decide) 0).congr
  intro N
  have h : exactSet 2 0 N = (range N).filter (fun n => Squarefree ((2*n)^2+1)) := by
    ext n; simp [exactSet,value]
  rw [h]

theorem original_ordinary_density :
    Tendsto (fun N : ℕ => (((range N).filter (fun n => Squarefree (n^2+1))).card:ℝ)/N)
      atTop (𝓝 eulerDensity) := by
  simpa only [exactSet,value,Nat.one_mul,Nat.add_zero,ordinary_mass] using
    (progression_density (d := 1) (by decide) 0)

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.multiples_density
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.multiples_lower
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.infinite_good_of_positive
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.rough_multiples
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.infinite_rough_squarefree
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.original_even_density
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.original_ordinary_density
