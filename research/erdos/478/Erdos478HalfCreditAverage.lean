import Erdos478WorstSurvivingHalf
import Erdos478HalfMassMean
import Erdos478PrimeProportions

/-! The bounded number of certified pairs surviving near-linear erasures has mean n/2. -/
namespace Erdos478.HalfDeficitDensity
open Filter Topology Finset RootMoments GapDensity PrimeSpacing EffectiveResolvent
open scoped Classical
noncomputable section

def primeEvent (P : ℕ → Prop) (p : ℕ) : ℝ := if P p then 1 else 0

theorem ordinary_event (X : ℕ) (P : ℕ → Prop) :
    ordinary X (primeEvent P) = primeFraction X P := by
  change (X.primeCounting:ℝ)⁻¹*(∑ p∈Nat.primesLE X, if P p then 1 else 0) = _
  rw [primeFraction,div_eq_inv_mul,card_filter]
  push_cast
  rfl

def credit (n b : ℕ) (c : ℝ) (p : ℕ) : ℕ :=
  min (min (halfMass n p) (pairCount n)) (worstDeficit c b p+b)

theorem credit_mean (pit : DegreeOnePrimeIdealTheorem) (n b : ℕ) {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => ordinary X (fun p => (credit n b c p : ℝ))) atTop (𝓝 ((n:ℝ)/2)) := by
  let A := countingAverage pit
  let a := (3+c)/2
  have ha : 3<a := by dsimp [a]; linarith
  have ac : a<c := by dsimp [a]; linarith
  let v (p : ℕ) : ℝ := ((min (halfMass n p) (pairCount n) : ℕ) : ℝ)
  let miss (p : ℕ) : ℝ := if Separated a p then 0 else v p - credit n b c p
  have limv : Tendsto (fun X => ordinary X v) atTop (𝓝 ((n:ℝ)/2)) := by
    obtain ⟨B,h⟩ := eventually_atTop.mp (eventually_mass_bound n)
    apply CollisionLaw.mean_of_change A B _ (half_mass_mean A n)
    intro p hp prime
    exact congrArg (fun m : ℕ => (m:ℝ)) (min_eq_left (h p hp.le prime))
  have no : Tendsto (fun X => ordinary X (primeEvent (fun p => ¬Separated a p))) atTop (𝓝 0) := by
    simp only [ordinary_event]
    have lim := (tendsto_const_nhds (x:=(1:ℝ))).sub (all_pairs_density_one ha)
    rw [sub_self] at lim
    exact lim.congr' ((fraction_complement (Separated a)).mono fun _ h => h.symm)
  have small : Tendsto (fun X => ordinary X miss) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun X => ((pairCount n:ℕ):ℝ) * ordinary X (primeEvent (fun p => ¬Separated a p)))
        atTop (𝓝 0) by simpa only [mul_zero] using no.const_mul ((pairCount n:ℕ):ℝ))
    · apply Eventually.of_forall
      intro X
      change 0 ≤ A.avg X miss
      rw [← map_zero (A.avg X)]
      apply A.mono
      intro p _
      by_cases h : Separated a p
      · simp [miss,h]
      · simp only [miss,if_neg h,Pi.zero_apply,sub_nonneg]
        exact Nat.cast_le.mpr (min_le_left (min (halfMass n p) (pairCount n)) (worstDeficit c b p+b))
    · apply Eventually.of_forall
      intro X
      change A.avg X miss ≤ ((pairCount n:ℕ):ℝ)*A.avg X (primeEvent (fun p => ¬Separated a p))
      rw [← smul_eq_mul,← map_smul]
      apply A.mono
      intro p _
      by_cases h : Separated a p
      · simp [miss,primeEvent,h]
      · simp [miss,primeEvent,h]
        have vb : v p ≤ ((pairCount n:ℕ):ℝ) := Nat.cast_le.mpr (min_le_right ..)
        linarith [show (0:ℝ) ≤ (credit n b c p:ℝ) from Nat.cast_nonneg _]
  obtain ⟨B,hB⟩ := eventually_atTop.mp (separated_worst_bound n b ac)
  apply CollisionLaw.mean_of_change A (b:=v-miss) B
  · intro p hp prime
    by_cases h : Separated a p
    · have bound := hB p hp.le prime h
      have e : credit n b c p = min (halfMass n p) (pairCount n) := min_eq_left ((min_le_left ..).trans bound)
      simp [miss,h,e,v]
    · simp [miss,h]
  · change Tendsto (fun X => ordinary X (v-miss)) atTop _
    simpa only [map_sub,sub_zero] using limv.sub small

#print axioms primeEvent
#print axioms ordinary_event
#print axioms credit
#print axioms credit_mean
end
end Erdos478.HalfDeficitDensity
