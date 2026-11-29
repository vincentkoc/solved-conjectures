import Erdos478EvenGapPartialRootPairs
import Erdos478PrimeSeparatedHalves
import Erdos478HalfPairAssembly

/-! Count the pairs in each open factorial half for a separated, possibly nonsplit even gap. -/
namespace Erdos478.HalfDeficitDensity
open Polynomial Finset GapFamilies PrimeSpacing RobustHalves SplittingDensity

theorem start_count_even {p r : ℕ} [Fact p.Prime] (pos : 0 < r)
    (good : cutoff (2*r) < p) : Even (starts (2*r) p).card := by
  have hk : 2 ≤ 2*r := by omega
  have fac : (2*r).factorial < p := (le_max_left ..).trans_lt good
  have large : 2 < p := (show 2 ≤ (2*r).factorial from Nat.factorial_le hk).trans_lt fac
  have odd : (2 : ZMod p) ≠ 0 := by
    have nv := (ZMod.natCast_eq_zero_iff 2 p).mp
    intro eq
    exact (Nat.not_dvd_of_pos_of_lt (by decide) large) (nv (by simpa using eq))
  rw [starts_count (by omega),endpoint_count hk good]
  have dm := gap_degree (show 0 < 2*r by omega)
  have sep := separable_mod_above_resultant (gapPoly (2*r))
    (by rw [dm.natDegree_eq]; omega)
    (by simpa [gapPoly] using (irreducible_gap_rat (show 0 < 2*r by omega)).separable)
    (p:=p) (show ((gapPoly (2*r)).resultant (gapPoly (2*r)).derivative).natAbs < p from
      (le_max_right ..).trans_lt good)
  simpa [gapPoly] using rational_roots_even (r:=r) odd (by simpa [gapPoly] using sep)

theorem nonsplit_halves {p r K : ℕ} [Fact p.Prime] (pos : 0 < r)
    (cap : 2*r ≤ K) (good : cutoff (2*r) < p) (apart : ¬ Cluster p K K)
    (J : Finset ℕ) (half : J ∈ ({Ico 1 (p/2), Ioo (p/2) p} : Finset (Finset ℕ))) :
    (inside J p (2*r)).card = (starts (2*r) p).card / 2 := by
  obtain ⟨q,hq⟩ := start_count_even pos good
  have fac : (2*r).factorial < p := (le_max_left ..).trans_lt good
  have large : 2 < p := (show 2 ≤ (2*r).factorial from Nat.factorial_le (show 2 ≤ 2*r by omega)).trans_lt fac
  have prime := (Fact.out : p.Prime)
  have odd : p = 2 * (p/2) + 1 := by rcases prime.eq_two_or_odd with eq|eq <;> omega
  have h := mirror_half_counts (starts (2*r) p) (p/2) (2*r) q (by omega)
    (fun i hi => by have := (mem_starts.mp hi).2.2.1; omega)
    (fun i hi => by
      have h := reflect_start (by omega : 2 ≤ 2*r) (even_two_mul r) fac hi
      rwa [show p-1=2*(p/2) by omega] at h)
    (fun i hi j hj lt => by
      by_contra! close
      exact apart ⟨i,j,2*r,2*r,mem_starts.mp hi,mem_starts.mp hj,cap,cap,lt.le,
        by omega,fun eq => lt.ne (Prod.mk.inj eq).1⟩)
  have target : (starts (2*r) p).card / 2 = q := by omega
  rw [target]
  have which : J = Ico 1 (p/2) ∨ J = Ioo (p/2) p := by simpa using half
  rcases which with rfl|rfl
  · rw [← h.1]
    congr 1
    apply filter_congr
    intro i hi
    have := (mem_starts.mp hi).1
    simp only [mem_Ico]
    omega
  · rw [← h.2.1]
    congr 1
    apply filter_congr
    intro i hi
    have := (mem_starts.mp hi).2.2.1
    simp only [mem_Ioo]
    omega

#print axioms start_count_even
#print axioms nonsplit_halves
end Erdos478.HalfDeficitDensity
