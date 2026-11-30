import HosoyaCyclotomicProgressionMean

/-! A mean exceeding the sum of two upper bounds leaves witnesses at unbounded primes. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open Erdos478 Erdos478.RootMoments Filter Topology
open scoped Classical
noncomputable section

theorem prime_outside_two (A : PrimeAverage) (U V W : ℕ→Prop) {u v w : ℝ}
    (hu : Tendsto (fun X => A.avg X (indicator U)) atTop (𝓝 u))
    (hv : Tendsto (fun X => A.avg X (indicator V)) atTop (𝓝 v))
    (hw : Tendsto (fun X => A.avg X (indicator W)) atTop (𝓝 w))
    (gap : v+w<u) (B : ℕ) : ∃ p>B, p.Prime ∧ U p ∧ ¬V p ∧ ¬W p := by
  by_contra! no
  let cut := indicator (fun p => B<p ∧ U p)
  have lim : Tendsto (fun X => A.avg X cut) atTop (𝓝 u) := by
    apply CollisionLaw.mean_of_change A B _ hu
    intro p large _
    simp [cut,indicator,large]
  have maj (X : ℕ) : A.avg X cut ≤ A.avg X (indicator V)+A.avg X (indicator W) := by
    rw [←map_add]
    apply A.mono
    intro p pr
    simp only [cut,indicator,Pi.add_apply]
    have forced : (B<p ∧ U p) → ¬V p → W p := fun h => no p h.1 pr h.2
    split_ifs <;> norm_num
    tauto
  exact gap.not_ge (le_of_tendsto_of_tendsto lim (hv.add hw) (Eventually.of_forall maj))

#print axioms prime_outside_two
end
end Arxiv.«2211.10788».PrimeIndexSeparation
