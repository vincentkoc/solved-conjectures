import ThetaMixedEulerProduct
import ThetaRamifiedBlockMean
import ThetaRamifiedAmplitudeCutoff

/-! Uniform asymptotics for the RMS primitive amplitude on every odd conductor. -/
namespace Arxiv.«2501.03234».ThetaMixedConductorAmplitude
open Filter Real ThetaRamifiedCharacterMean ThetaConductorFactorProduct ThetaMixedEulerProduct
open ThetaRamifiedEulerFactors ThetaPrimeConductorProduct ThetaSpectralVariance
noncomputable section

theorem magnitude {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    |avg (q:=q) target-4*sqrt (law q)|≤ε := by
  have h : 0<ε/12 := by positivity
  have e : 0<ε/3 := by positivity
  obtain ⟨s,hs,hu⟩ := ((ThetaRamifiedAmplitudeCutoff.near e).and (uniform (sq_pos_of_pos h))).exists
  filter_upwards [hs,ThetaRamifiedBlockMean.original s e] with q ha hb
  intro inst ho
  have a := @ha inst ho
  have b := @hb inst ho
  have L := zero_le_one.trans (law_bounds q).1
  have F := zero_le_one.trans (partial_bounds q s).1
  have E := ThetaUnramifiedTensorMean.root_close (sqrt_nonneg (law q)) (sqrt_nonneg (finiteEnergy q s)) h.le
    (by simpa only [sq_sqrt L,sq_sqrt F] using hu q)
  have u := abs_sub_le (avg (q:=q) target) (avg (q:=q) (finiteAmplitude s)) (4*sqrt (finiteEnergy q s))
  have v := abs_sub_le (avg (q:=q) target) (4*sqrt (finiteEnergy q s)) (4*sqrt (law q))
  rw [←mul_sub,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤4),abs_sub_comm (sqrt (finiteEnergy q s))] at v
  linarith only [u,v,a,b,E]

theorem squared {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
    |(avg (q:=q) target)^2-16*law q|≤ε := by
  let D := 1+8*sqrt productValue
  have hD : 0<D := by dsimp [D];positivity
  let δ := min 1 (ε/D)
  have hδ : 0<δ := lt_min (by norm_num) (div_pos he hD)
  filter_upwards [magnitude hδ] with q H
  intro inst ho
  let a := avg (q:=q) target
  let b := 4*sqrt (law q)
  have A : 0≤a := avg_nonneg _
  have B : 0≤b := by dsimp [b];positivity
  have hd : |a-b|≤δ := @H inst ho
  have cap := sqrt_le_sqrt (law_bounds q).2
  have E : a+b≤D := by
    have := (abs_le.mp hd).2
    have one : δ≤1 := min_le_left ..
    dsimp [b,D] at this ⊢
    linarith only [this,cap,one]
  have b₂ : b^2=16*law q := by dsimp [b];rw [mul_pow,sq_sqrt (zero_le_one.trans (law_bounds q).1)];ring
  change |a^2-16*law q|≤ε
  rw [←b₂,show a^2-b^2=(a-b)*(a+b) by ring,abs_mul,abs_of_nonneg (add_nonneg A B)]
  exact (mul_le_mul (hd.trans (min_le_right ..)) E (add_nonneg A B) (div_pos he hD).le).trans
    (le_of_eq (div_mul_cancel₀ ε hD.ne'))

theorem layer {ε : ℝ} (he : 0<ε) : ∀ᶠ q : ℕ in atTop,Odd q →
    |(q:ℝ)^2*ThetaAllConductorEnergy.energy q-16/π^2*pop q*law q|≤ε := by
  have hπ : 0<π^2 := sq_pos_of_pos pi_pos
  filter_upwards [squared (mul_pos he hπ),population_pos,eventually_gt_atTop 1] with q H G hq
  intro ho
  letI : NeZero q := ⟨ho.pos.ne'⟩
  have hp : 0≤pop q := by unfold pop; positivity
  rw [ThetaRamifiedCharacterMean.exact ho hq (G ho),
    show pop q*(avg (q:=q) target)^2/π^2-16/π^2*pop q*law q =
      pop q*(((avg (q:=q) target)^2-16*law q)/π^2) by ring,
    abs_mul,abs_of_nonneg hp,abs_div,abs_of_pos hπ]
  have B := (div_le_iff₀ hπ).mpr (@H _ ho)
  exact (mul_le_mul (population_le ho) B (by positivity) zero_le_one).trans_eq (one_mul _)

#print axioms magnitude
#print axioms squared
#print axioms layer
end
end Arxiv.«2501.03234».ThetaMixedConductorAmplitude
