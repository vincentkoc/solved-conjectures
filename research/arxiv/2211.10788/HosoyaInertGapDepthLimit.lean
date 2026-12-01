import HosoyaInertGapFiniteProducts
import HosoyaInertGapDeepTargets
import HosoyaProgressionDensityTransfer

/-! At fixed auxiliary support, increasing the rectangle loses only primes
where a target coindex is divisible by a deep prime power. -/
namespace Arxiv.«2211.10788».NormOrderGaps
open Finset Filter Topology PrimaryObstructions ProgressionDensities JointCoindexLaw
open Erdos478 Erdos478.FrobeniusCounts Erdos478.RootMoments
open scoped Classical
noncomputable section

def occursAt (q p : ℕ) := ∃ hp : Fact p.Prime, ∃ h t : ℕ, @Gap q h (top h t) p hp
def occursIn (s : Finset Nat.Primes) (p : ℕ) := ∃ i : s, occursAt i.val.val p

theorem share_of_mean (pit : GapDensity.DegreeOnePrimeIdealTheorem) (P : ℕ → Prop) (c : ℝ)
    (lim : Tendsto (fun X => (GapDensity.countingAverage pit).avg X (fun p => if P p then (1:ℝ) else 0)) atTop (𝓝 c)) :
    Tendsto (share P) atTop (𝓝 c) := by
  apply lim.congr
  intro X
  change (X.primeCounting:ℝ)⁻¹*(∑ p∈X.primesLE,if P p then (1:ℝ) else 0)=_
  rw [share,div_eq_inv_mul,natCast_card_filter]

theorem box_share (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes)
    (odds : ∀q∈s,Odd q.val) (R : ℕ) :
    Tendsto (share (fun p => ¬finiteEvent s R p)) atTop (𝓝 (∏ i : s, (1-boxMass i.val.val R))) := by
  apply share_of_mean pit
  apply (product_mean (GapDensity.countingAverage pit) s odds R).congr
  intro X
  congr 1
  funext p
  by_cases h : finiteEvent s R p <;> simp [h]

theorem deep_cover {p : ℕ} [Fact p.Prime] (big : 11<p) (s : Finset Nat.Primes) (R : ℕ)
    (clear : ¬∃ i : s,deep (i.val.val^R) p) : occursIn s p ↔ finiteEvent s R p := by
  constructor
  · rintro ⟨i,inst,h,t,g⟩
    let q := i.val.val
    have jp := target_index_pos big
    have bound : top h t<R := by
      by_contra! large
      apply clear
      refine ⟨i,?_⟩
      unfold deep
      apply (target_iff_full big (pow_pos i.val.property.pos R)).mp
      exact (i.val.property.pow_dvd_iff_le_factorization jp.ne').mpr (large.trans g.2.2.ge)
    exact ⟨i,inst,(⟨h,by unfold top at bound;omega⟩,⟨t,by unfold top at bound;omega⟩),g⟩
  · rintro ⟨i,inst,⟨h,t⟩,g⟩
    exact ⟨i,inst,h,t,g⟩

theorem share_exists {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop) (X : ℕ) :
    share (fun p => ∃ i, P i p) X ≤ ∑ i,share (P i) X := by
  let S := fun i => X.primesLE.filter (P i)
  let E := @Finset.filter ℕ (fun p => ∃ i,P i p) (fun _ => Classical.propDecidable _) X.primesLE
  have sub : E ⊆ univ.biUnion S := by
    intro p h
    obtain ⟨px,i,hit⟩ := (@Finset.mem_filter ℕ (fun p => ∃ i,P i p) (fun _ => Classical.propDecidable _) _ _).mp h
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨px,hit⟩⟩
  simp only [share,←sum_div]
  have cnt := (card_le_card sub).trans card_biUnion_le
  dsimp only [S,E] at cnt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast cnt

theorem depth_limit (pit : GapDensity.DegreeOnePrimeIdealTheorem) (s : Finset Nat.Primes) (odds : ∀q∈s,Odd q.val) :
    Tendsto (share (fun p => ¬occursIn s p)) atTop (𝓝 (∏ i : s, (1-gapMass i.val.val))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let c := ∏ i : s,(1-gapMass i.val.val)
  let val := fun R => ∏ i : s,(1-boxMass i.val.val R)
  have prod : Tendsto val atTop (𝓝 c) :=
    tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (box_limit i.val.property)
  have dec : Tendsto (fun R : ℕ => ∑ i : s,deepMass (i.val.val^R)) atTop (𝓝 0) := by
    simpa only [sum_const_zero] using tendsto_finsetSum (univ : Finset s) (fun i _ => deep_zero i.val.property)
  obtain ⟨R,near,small⟩ := ((Metric.tendsto_nhds.mp prod (ε/4) (by positivity)).and
    (dec.eventually_lt_const (show 0<ε/4 by positivity))).exists
  let E := fun p => ∃ i : s,deep (i.val.val^R) p
  have lim := tendsto_finsetSum (univ : Finset s) (fun i _ =>
    share_of_mean pit (deep (i.val.val^R)) _ (deep_mean _ (odds i.val i.property).pow))
  have base := box_share pit s odds R
  have tiny : Tendsto (fun X : ℕ => (12:ℝ)/X.primeCounting) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  filter_upwards [lim.eventually_lt_const (show (∑ i : s,deepMass (i.val.val^R))<ε/3 by linarith),
    Metric.tendsto_nhds.mp base (ε/4) (by positivity),tiny.eventually_lt_const (show 0<ε/12 by positivity)] with X tail hit rem
  have cmp := share_distance (A:=fun p => ¬occursIn s p) (B:=fun p => ¬finiteEvent s R p) (E:=E) 11 X
    (fun p pr big good => by let : Fact p.Prime := ⟨pr⟩;exact not_congr (deep_cover big s R good))
  have upper := share_exists (fun i : s => deep (i.val.val^R)) X
  change share E X≤_ at upper
  change dist _ _≤(12:ℝ)/X.primeCounting+share E X at cmp
  change dist _ (val R)<_ at hit
  change dist _ c<_
  linarith only [dist_triangle (share (fun p => ¬occursIn s p) X) (share (fun p => ¬finiteEvent s R p) X) c,
    dist_triangle (share (fun p => ¬finiteEvent s R p) X) (val R) c,cmp,upper,tail,hit,rem,near,ep]

#print axioms share_of_mean
#print axioms box_share
#print axioms deep_cover
#print axioms depth_limit
end
end Arxiv.«2211.10788».NormOrderGaps
