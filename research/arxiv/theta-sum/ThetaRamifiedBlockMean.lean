import ThetaUnramifiedTensorMean
import ThetaRamifiedAmplitudeCutoff

/-! Uniform second moments for finite products across all ramification patterns. -/
namespace Arxiv.«2501.03234».ThetaRamifiedBlockMean
open Finset Filter Real DirichletCharacter ThetaRamifiedCharacterMean ThetaUnramifiedTensorMean
open ThetaShiftedEulerSeries ThetaConductorFactorProduct ThetaFinitePhaseApproximation
open ThetaRamifiedEulerFactors ThetaPrimitiveMomentLower
noncomputable section

theorem norm_eq {q : ℕ} (f : Char q → ℂ) : avg (fun χ => (‖f χ‖:ℂ))=avg f := by
  have e : avg (fun χ => (‖f χ‖:ℂ))^2=avg f^2 := by rw [square,square];simp
  nlinarith only [e,avg_nonneg (fun χ => (‖f χ‖:ℂ)),avg_nonneg f]

theorem modulus_close {q : ℕ} (f g : Char q → ℂ) {ε : ℝ} (he : 0≤ε)
    (h : ∀ χ∈good q,|‖f χ‖-‖g χ‖|≤ε) : |avg f-avg g|≤ε := by
  rw [←norm_eq f,←norm_eq g]
  apply close he
  have H := sum_le_sum (s:=good q) (fun χ hχ => pow_le_pow_left₀ (abs_nonneg _) (h χ hχ) 2)
  simpa only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sum_const,nsmul_eq_mul,
    mul_comm (ε^2)] using H

theorem scaled {q : ℕ} (c : ℝ) (hc : 0≤c) (f : Char q → ℂ) : avg (fun χ => (c:ℂ)*f χ)=c*avg f := by
  have eq : avg (fun χ => (c:ℂ)*f χ)^2=(c*avg f)^2 := by
    rw [square,mul_pow,square]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc,mul_pow,←mul_sum]
    ring
  nlinarith only [eq,avg_nonneg (fun χ => (c:ℂ)*f χ),mul_nonneg hc (avg_nonneg f)]

theorem unramified (s : Finset OddPrime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q → (∀ j∈s,¬j.val∣q) →
      |avg (q:=q) (phase s)-sqrt (blockEnergy s)|≤ε := by
  have δ : 0<ε/4 := by positivity
  have L := ((ThetaFinitePhaseApproximation.limit s).sqrt).eventually (Metric.ball_mem_nhds _ δ)
  obtain ⟨B,hU,hL⟩ := ((ThetaFinitePhaseApproximation.uniform s δ).and L).exists
  filter_upwards [tensor s B δ] with q H
  intro inst ho hu
  have A := @H inst ho hu
  have Bn : |avg (q:=q) (phase s)-avg (q:=q) (sampled s B)|≤ε/4 := by
    apply modulus_close _ _ δ.le
    intro χ _
    let z (j : OddPrime) := χ (j.val:ZMod q)
    have hz (j) (hj : j∈s) : ‖z j‖=1 := unit_value j.property.1 (hu j hj) χ
    have e := (abs_norm_sub_norm_le ..).trans (hU z hz)
    have p : ‖∏ j∈s,z j*localValue j.val (z j)‖=‖∏ j∈s,localValue j.val (z j)‖ := by
      simp only [prod_mul_distrib,norm_mul,norm_prod]
      rw [prod_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht => hz t ht)]
      simp
    rw [p,abs_sub_comm] at e
    exact e
  have lv : |sqrt (polyEnergy s B)-sqrt (blockEnergy s)|<ε/4 := hL
  have T := abs_sub_le (avg (q:=q) (phase s)) (avg (q:=q) (sampled s B)) (sqrt (polyEnergy s B))
  have U := abs_sub_le (avg (q:=q) (phase s)) (sqrt (polyEnergy s B)) (sqrt (blockEnergy s))
  linarith only [A,Bn,lv,T,U,he]

theorem one_le_ram (t : OddPrime) : 1≤ramValue t := by
  have ht := gt_one t
  have h : 0<(t.val:ℝ)^2-1 := by nlinarith
  dsimp [ramValue];linarith only [one_div_pos.mpr h]

theorem scalar_bounds (q : ℕ) (s : Finset OddPrime) : 1≤ scalar q s ∧ scalar q s≤∏ j∈s,ramValue j :=
  ⟨one_le_prod (fun j _ => one_le_ram j),prod_le_prod_of_subset_of_one_le (filter_subset ..)
    (fun j _ => zero_le_one.trans (one_le_ram j)) (fun j _ _ => one_le_ram j)⟩

theorem original (s : Finset OddPrime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ q : ℕ in atTop,∀ [NeZero q],Odd q →
      |avg (q:=q) (finiteAmplitude s)-4*sqrt (finiteEnergy q s)|≤ε := by
  let D := 4*∏ j∈s,ramValue j
  have hD : 0<D := mul_pos (by norm_num) (prod_pos (fun i _ => zero_lt_one.trans_le (one_le_ram i)))
  have δ := div_pos he hD
  have all : ∀ᶠ q : ℕ in atTop,∀ u∈s.powerset,∀ [NeZero q],Odd q → (∀ j∈u,¬j.val∣q) →
      |avg (q:=q) (phase u)-sqrt (blockEnergy u)|≤ε/D :=
    (eventually_all_finset s.powerset).mpr (fun u _ => unramified u δ)
  filter_upwards [all] with q hu
  intro inst ho
  have hf := @hu (free q s) (mem_powerset.mpr (filter_subset ..)) inst ho (fun _ h => (mem_filter.mp h).2)
  have ⟨h₁,h₂⟩ := scalar_bounds q s
  have a : 0≤ scalar q s := zero_le_one.trans h₁
  have b : 0≤4*scalar q s := by positivity
  have e : (finiteAmplitude (q:=q) s)=fun χ => ((4*scalar q s:ℝ):ℂ)*phase (free q s) χ := by
    funext χ;simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,phase] using exact s χ
  rw [e,scaled _ b,ThetaRamifiedEulerFactors.energy,sqrt_mul (sq_nonneg _),sqrt_sq a]
  rw [show (4:ℝ)*(scalar q s*sqrt (blockEnergy (free q s)))=(4*scalar q s)*sqrt (blockEnergy (free q s)) by ring,
    ←mul_sub,abs_mul,abs_of_nonneg b]
  apply (mul_le_mul_of_nonneg_left hf b).trans
  calc _ ≤ D*(ε/D) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ (by norm_num)) δ.le
       _ = ε := by field_simp

#print axioms unramified
#print axioms original
end
end Arxiv.«2501.03234».ThetaRamifiedBlockMean
