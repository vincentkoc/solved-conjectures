import NearSquarePrimeDensityZero
import NearSquareRoughCandidates

/-! # Direct comparison with the prime predicate on the original inputs -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

theorem original_type : (type_of% PrimesAndPerfectSquares.infinite_prime_sq_add_one) ↔
    {n : ℕ | Prime (n^2+1)}.Infinite := Iff.rfl

def progressionPrimes (d a N : ℕ) : Finset ℕ := (range N).filter (fun n => Prime (value d a n))

theorem prime_progression_zero {d : ℕ} (hd : 0<d) (a : ℕ) :
    Tendsto (fun N : ℕ => ((progressionPrimes d a N).card:ℝ)/N) atTop (𝓝 0) := by
  have hcount (N) : (progressionPrimes d a N).card ≤ (primeInputs (d*N+a)).card := by
    let f := fun n : ℕ => d*n+a
    apply Finset.card_le_card_of_injOn f _ (show Function.Injective f from
      fun _ _ h => Nat.eq_of_mul_eq_mul_left hd (Nat.add_right_cancel h)).injOn
    intro n hn
    obtain ⟨hn,hp⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (mem_range.mp hn) hd) a),hp⟩
  have hinf : Tendsto (fun N : ℕ => d*N+a) atTop atTop := by
    apply tendsto_atTop_mono' _ (Eventually.of_forall (fun n => ?_)) tendsto_id
    change n ≤ d*n+a
    nlinarith [Nat.mul_le_mul_right n hd]
  have hh := (original_prime_density_zero.comp hinf).mul (dilation_ratios hd a).1
  rw [zero_mul] at hh
  apply squeeze_zero' (Eventually.of_forall fun _ => by positivity) _ hh
  filter_upwards [eventually_gt_atTop 0] with N hn
  have hh' := div_le_div_of_nonneg_right (show ((progressionPrimes d a N).card:ℝ) ≤ (primeInputs (d*N+a)).card
    by exact_mod_cast hcount N) (Nat.cast_nonneg N)
  have hpos : (0:ℝ) < ((d*N+a:ℕ):ℝ) := by exact_mod_cast (show 0<d*N+a by positivity)
  apply hh'.trans_eq
  change _ = _ / ((d*N+a:ℕ):ℝ) * (((d*N+a:ℕ):ℝ)/N)
  field_simp

def squarefreeNonprimes (d a N : ℕ) := (exactSet d a N).filter (fun n => ¬Prime (value d a n))

theorem squarefree_nonprime_density {d : ℕ} (hd : 0<d) (a : ℕ) :
    Tendsto (fun N : ℕ => ((squarefreeNonprimes d a N).card:ℝ)/N) atTop (𝓝 (density d a)) := by
  have he (N) : (progressionPrimes d a N).card + (squarefreeNonprimes d a N).card =
      (exactSet d a N).card := by
    have h := Finset.card_filter_add_card_filter_not (s := exactSet d a N) (fun n => Prime (value d a n))
    have hs : (exactSet d a N).filter (fun n => Prime (value d a n)) = progressionPrimes d a N := by
      ext n
      simp only [exactSet,progressionPrimes,mem_filter]
      constructor
      · exact fun h => ⟨h.1.1,h.2⟩
      · exact fun h => ⟨⟨h.1,h.2.squarefree⟩,h.2⟩
    rwa [hs] at h
  have h := (progression_density hd a).sub (prime_progression_zero hd a)
  rw [sub_zero] at h
  apply h.congr
  intro N
  have hh : ((progressionPrimes d a N).card:ℝ) + (squarefreeNonprimes d a N).card =
      (exactSet d a N).card := by exact_mod_cast he N
  change _ / _ - _ / _ = _ / _
  rw [← hh,add_div]
  ring

open scoped Classical in
/-- After every fixed small-prime sieve, a positive-density subprogression still consists
predominantly of squarefree composite values of the original quadratic. -/
theorem rough_squarefree_composite_density (K : ℕ) :
    let d := (max K 2).factorial
    ∃ c : ℝ, 8/9 < c ∧ Tendsto (fun N : ℕ => (((range N).filter fun n =>
      let m := d*(n+1)
      Even m ∧ rough K m ∧ Squarefree (m^2+1) ∧ 1 < m^2+1 ∧ ¬Prime (m^2+1)).card:ℝ)/N)
        atTop (𝓝 c) := by
  classical
  let d := (max K 2).factorial
  have hd : 0<d := Nat.factorial_pos _
  have hm : mass d d (stridePrimes d) = 1 := by
    apply Finset.prod_eq_one
    intro p hp
    have hpd := (mem_stridePrimes hd p).mp hp
    apply mass_of_stride_prime p hpd
    intro h
    let : Fact p.val.Prime := ⟨p.prop⟩
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr h
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpd
    simp [hz] at hh
  have heq : density d d = density d 0 := by
    rw [progression_correction hd d,hm,mul_one,multiples_density hd]
  refine ⟨density d d,heq ▸ multiples_lower hd,?_⟩
  apply (squarefree_nonprime_density hd d).congr
  intro N
  have hf : squarefreeNonprimes d d N = (range N).filter (fun n =>
      let m := d*(n+1)
      Even m ∧ rough K m ∧ Squarefree (m^2+1) ∧ 1 < m^2+1 ∧ ¬Prime (m^2+1)) := by
    ext n
    have he : Even (d*(n+1)) := even_iff_two_dvd.mpr
      ((Nat.dvd_factorial (by decide : 0<2) (le_max_right K 2)).trans (dvd_mul_right d (n+1)))
    have hr : rough K (d*(n+1)) := rough_multiples K (n+1)
    have hgt : 1 < (d*(n+1))^2+1 := by
      have : 0 < (d*(n+1))^2 := by positivity
      omega
    have hv : value d d n = (d*(n+1))^2+1 := by simp [value,Nat.mul_add]
    simp only [squarefreeNonprimes,exactSet,mem_filter,hv,he,hr,hgt,true_and]
    tauto
  change ((squarefreeNonprimes d d N).card:ℝ)/N = _
  rw [hf]

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.original_type
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.prime_progression_zero
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.squarefree_nonprime_density
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.rough_squarefree_composite_density
