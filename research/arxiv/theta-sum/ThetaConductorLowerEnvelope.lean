import ThetaOddPrimorialModel

/-! Sharp positive lower envelope for normalized variance along the odd conductors. -/
namespace Arxiv.«2501.03234».ThetaConductorLowerEnvelope
open Finset Filter Real ThetaOddConductorAsymptotic ThetaRamificationRatio
open ThetaRamifiedPopulationCorrection ThetaPrimeConductorProduct ThetaAllConductorEnergy
open ThetaConductorPowerLimits ThetaConductorFactorProduct ThetaPrimitiveConductorCount ThetaOddPrimorialModel
noncomputable section

def block (s : Finset OddPrime) := ∏ t∈s,minimum t
def endpoint := constant*∏' t : OddPrime,minimum t

theorem local_bounds (t : OddPrime) : 0≤ minimum t ∧ minimum t≤1 := by
  have A := ratio_bounds t
  have B := factor_bounds t.property.2
  exact ⟨mul_nonneg A.1.le B.1,(mul_le_of_le_one_right A.1.le B.2).trans A.2⟩

theorem product : HasProd minimum (∏' t : OddPrime,minimum t) := by
  have anti : Antitone block := fun s t hs => prod_le_prod_of_subset_of_le_one hs
    (fun i _ => (local_bounds i).1) (fun i _ _ => (local_bounds i).2)
  have bdd : BddBelow (Set.range block) := ⟨0,by rintro _ ⟨s,rfl⟩;exact prod_nonneg (fun t _ => (local_bounds t).1)⟩
  have H : HasProd minimum (⨅ s,block s) := tendsto_atTop_ciInf anti bdd
  exact H.multipliable.hasProd

theorem below {q : ℕ} (ho : Odd q) : endpoint≤prediction q := by
  have HK : 0≤constant := mul_nonneg (by positivity) (zero_le_one.trans
    ((ThetaMixedEulerProduct.law_bounds 1).1.trans (ThetaMixedEulerProduct.law_bounds 1).2))
  rw [endpoint,combined ho]
  apply mul_le_mul_of_nonneg_left _ HK
  apply le_trans (b:=block (divisors q))
  · apply le_of_tendsto product
    filter_upwards [eventually_ge_atTop (divisors q)] with s hs
    exact prod_le_prod_of_subset_of_le_one hs (fun i _ => (local_bounds i).1) (fun i _ _ => (local_bounds i).2)
  · apply Finset.prod_le_prod (fun t _ => (local_bounds t).1)
    intro t _
    apply mul_le_mul_of_nonneg_left _ (ratio_bounds t).1.le
    unfold ThetaExactPrimitivePopulation.localFactor
    split_ifs
    · exact le_rfl
    · exact (factor_bounds t.property.2).2

theorem primorial : Tendsto (fun s : Finset OddPrime => ((level s:ℕ):ℝ)^2*energy (level s)) atTop (nhds endpoint) := by
  have H := all.comp top
  have P : Tendsto (fun s : Finset OddPrime => model (level s)) atTop (nhds endpoint) :=
    (product.const_mul constant).congr (fun s => (realize s).symm)
  simpa only [Function.comp_def,sub_add_cancel,zero_add] using H.add P

theorem positive : 0<endpoint := by
  obtain ⟨c,C,hc,_,H⟩ := ThetaAllConductorEnergy.original
  apply hc.trans_le (ge_of_tendsto primorial ?_)
  filter_upwards [top.eventually_gt_atTop 1] with s hs
  have D : 0<((level s:ℕ):ℝ)^2 := sq_pos_of_pos (Nat.cast_pos.mpr (odd s).pos)
  have A := (div_le_iff₀ D).mp (H (level s) (odd s) hs).1
  simpa only [mul_comm] using A

def odds : Filter ℕ := atTop ⊓ principal {q : ℕ | Odd q}
theorem odd_seq : Tendsto level atTop odds := tendsto_inf.mpr ⟨top,tendsto_principal.mpr (.of_forall odd)⟩
instance : NeBot odds := odd_seq.neBot

theorem sharp : liminf (fun q : ℕ => (q:ℝ)^2*energy q) odds=endpoint := by
  have E : ∀ᶠ q in odds,Odd q := (eventually_principal.mpr fun _ h => h).filter_mono inf_le_right
  have up := (ThetaConductorUpperEnvelope.ceiling (lt_add_one constant)).filter_mono (show odds≤atTop from inf_le_left)
  have C := isCoboundedUnder_ge_of_eventually_le odds (up.mono (fun q h => h.le))
  have D : odds.IsBoundedUnder (·≥·) (fun q : ℕ => (q:ℝ)^2*energy q) := by
    refine ⟨0,?_⟩
    change ∀ᶠ q : ℕ in odds,0≤(q:ℝ)^2*energy q
    filter_upwards [E,(eventually_gt_atTop (1:ℕ)).filter_mono (show odds≤atTop from inf_le_left)] with q ho hq
    exact mul_nonneg (sq_nonneg _) (ThetaAllConductorEnergy.positive ho hq).le
  apply le_antisymm
  · apply (liminf_le_iff C D).mpr
    intro y hy
    exact odd_seq.frequently (primorial.eventually_lt_const hy).frequently
  · apply (le_liminf_iff C D).mpr
    intro y hy
    have H := ThetaOddConductorAsymptotic.original (show 0<(endpoint-y)/2 by linarith)
    filter_upwards [E,H.filter_mono (show odds≤atTop from inf_le_left)] with q ho hq
    linarith only [(abs_le.mp (hq ho)).1,below ho,hy]

#print axioms below
#print axioms primorial
#print axioms positive
#print axioms sharp
end
end Arxiv.«2501.03234».ThetaConductorLowerEnvelope
