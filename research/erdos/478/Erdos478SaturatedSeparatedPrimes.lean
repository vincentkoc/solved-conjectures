import Erdos478SpacingPowerIntervals
import Erdos478FactorialEndpointCounts

/-! # Many primes with saturated gap counts and widely separated collisions -/
namespace Erdos478.PrimeSpacing
open Filter Finset Polynomial PowerIntervals SplittingDensity
open scoped Classical
noncomputable section

/-- All prescribed gap counts are attained in the canonical positive interval,
and their sum is a lower bound for the missing nonzero factorial residues. -/
def SaturatedGaps (L m p : ℕ) : Prop :=
  m ∣ p-1 ∧ (∀ k∈Ico 2 (L+2), (endpoints k p).card=k) ∧
    ((Ico 1 p).image (fun n => n.factorial%p)).card+((L+2).choose 2-1)≤p-1

private theorem saturated_primes (L m : ℕ) (hm : 0<m) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^r≤(witnesses (SaturatedGaps L m) r X).card := by
  obtain ⟨t,ht,_,B,test⟩ := GapFamilies.progression_splitting_test L m hm
  let S := Ico 2 (L+2)
  apply splitting_primes_in_power_intervals t ht _ (max B (S.sup cutoff)) _ hr hr'
  intro p big hp split
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨congruent,family,_,bound⟩ := test p ((le_max_left ..).trans_lt big) hp split
  have hk (k) (hit : k∈S) : 2≤k := (mem_Ico.mp hit).1
  have nz (k) (hit : k∈S) : descPochhammer (ZMod p) k-1≠0 := by
    have pos := hk k hit
    simpa [gapPoly] using ((gap_degree (by omega : 0<k)).monic.map (Int.castRingHom (ZMod p))).ne_zero
  have components := (splits_prod_iff nz).mp family
  refine ⟨congruent,?_,?_⟩
  · intro k hit
    apply (saturated_iff (hk k hit) ((le_sup (f:=cutoff) hit).trans_lt ((le_max_right ..).trans_lt big))).mp
    simpa [gapPoly] using components k hit
  · have hpos := Nat.choose_pos (show 2≤L+2 by omega)
    omega

/-- For every fixed progression, length cap and power interval, polynomially
many primes attain all the gap counts and avoid every close pair of short collisions. -/
theorem saturated_separated_primes (L m : ℕ) (hm : 0<m) {a b α : ℝ}
    (ha : 0≤a) (hb : 0≤b) (pos : 0<4*a+b) (small : 4*a+b<1)
    (A B : ℕ) (hα : 0<α) (hα' : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α ≤ (witnesses (fun p =>
      SaturatedGaps L m p ∧ ¬Cluster p (powerCut A a p) (powerCut B b p)) α X).card :=
  discard_clusters _ (saturated_primes L m hm) ha hb pos small A B hα hα'

/-- Specializing to fixed lengths gives any prescribed power below one as a lower
bound for the distance between distinct starts. The number of witnesses in each
power interval still exceeds every fixed power below one in its own interval. -/
theorem saturated_fixed_gaps (L m : ℕ) (hm : 0<m) {b α : ℝ}
    (hb : 0<b) (hb' : b<1) (hα : 0<α) (hα' : α<1) :
    ∀ᶠ X : ℕ in atTop, (X:ℝ)^α ≤ (witnesses (fun p =>
      SaturatedGaps L m p ∧ ¬Cluster p (L+1) ⌊(p:ℝ)^b⌋₊) α X).card := by
  simpa [powerCut] using saturated_separated_primes L m hm (a:=0) (b:=b) le_rfl hb.le
    (by simpa using hb) (by simpa using hb') (L+1) 1 hα hα'

#print axioms SaturatedGaps
#print axioms saturated_separated_primes
#print axioms saturated_fixed_gaps
end
end Erdos478.PrimeSpacing
