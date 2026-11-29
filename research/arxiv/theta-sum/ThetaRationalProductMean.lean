import ThetaProductCutoff
import ThetaPrimeCharacterRMS
import ThetaFinitePhaseApproximation

/-! Prime-character second moments on a fixed finite product of rational local factors. -/
namespace Arxiv.«2501.03234».ThetaRationalProductMean
open Finset Filter Real DirichletCharacter ThetaProductCutoff ThetaConductorFactorProduct
open ThetaShiftedEulerSeries ThetaPrimeCharacterRMS ThetaPrimitiveMomentLower ThetaFinitePhaseApproximation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def sample (s : Finset OddPrime) (B : ℕ) (χ : DirichletCharacter ℂ p) : ℂ :=
  4*∏ j∈s,trunc j.val (χ (j.val:ZMod p)) B

theorem rms_norm (f : DirichletCharacter ℂ p → ℂ) : rms (fun χ => (‖f χ‖:ℂ))=rms f := by
  have e : rms (fun χ => (‖f χ‖:ℂ))^2=rms f^2 := by
    rw [square,square];simp
  nlinarith only [e,nonneg (fun χ => (‖f χ‖:ℂ)), nonneg f]

theorem modulus_close (hp : 2<p) (f g : DirichletCharacter ℂ p → ℂ) {ε : ℝ} (he : 0≤ε)
    (h : ∀ χ∈good p,|‖f χ‖-‖g χ‖|≤ε) : |rms f-rms g|≤ε := by
  rw [←rms_norm f,←rms_norm g]
  apply close _ _ he
  have H := sum_le_sum (s:=good p) (fun χ hχ => pow_le_pow_left₀ (abs_nonneg _) (h χ hχ) 2)
  simp only [sum_const,nsmul_eq_mul] at H
  simp only [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have K := ThetaShortPrimeOrthogonality.count hp
  nlinarith only [H,congrArg (fun t : ℝ => t*ε^2) K]

theorem sample_mean (s : Finset OddPrime) (B : ℕ) : ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    rms (p:=p) (sample s B)=4*sqrt (polyEnergy s B) := by
  let t := fun i : s => i.val.val
  have H := ThetaPrimeTensorEnergy.tensor t (fun i => i.val.property.1)
    (fun i j h => Subtype.ext (Subtype.ext h)) (fun i (a : Fin B) => coeff (t i) a.val)
  filter_upwards [H] with p h
  intro inst
  have eq (χ : DirichletCharacter ℂ p) : (∏ i : s,∑ a : Fin B,(coeff (t i) a.val:ℂ)*χ (t i:ZMod p)^a.val) =
      ∏ j∈s,trunc j.val (χ (j.val:ZMod p)) B := by
    rw [Finset.prod_subtype s (fun _ => Iff.rfl)]
    apply prod_congr rfl;intro i _
    exact Fin.sum_univ_eq_sum_range (fun n => term ((t i):ℝ) (χ (t i:ZMod p)) n) B
  have en : (∏ i : s,∑ a : Fin B,coeff (t i) a.val^2)=polyEnergy s B := by
    rw [polyEnergy,Finset.prod_subtype s (fun _ => Iff.rfl)]
    apply prod_congr rfl;intro i _
    exact Fin.sum_univ_eq_sum_range (fun n => coeff ((t i):ℝ) n^2) B
  have h' := @h inst
  simp_rw [eq,en] at h'
  have hφ := Nat.cast_pos (α:=ℝ).mpr (Nat.totient_pos.mpr (Fact.out (p:=p.Prime)).pos)
  have S : rms (p:=p) (sample s B)^2=16*polyEnergy s B := by
    rw [square]
    simp only [sample,norm_mul,Complex.norm_ofNat,mul_pow,←mul_sum]
    field_simp
    nlinarith only [h']
  have E : 0≤polyEnergy s B := prod_nonneg (fun i _ => sum_nonneg (fun _ _ => sq_nonneg _))
  nlinarith only [S,sq_sqrt E,Real.sqrt_nonneg (polyEnergy s B),nonneg (p:=p) (sample s B)]

theorem approximate (s : Finset OddPrime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ B : ℕ in atTop,∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    |rms (p:=p) (sample s B)-rms (p:=p) (finiteAmplitude s)| ≤ ε := by
  filter_upwards [ThetaFinitePhaseApproximation.uniform s (show 0<ε/4 by positivity)] with B H
  filter_upwards [ThetaProductCutoff.exact s,eventually_gt_atTop (2+∑ i∈s,i.val)] with p h hp
  intro inst
  apply modulus_close (by omega) _ _ he.le
  intro χ _
  let z (j : OddPrime) := χ (j.val:ZMod p)
  have hz (j) (hj : j∈s) : ‖z j‖=1 := by
    have e := single_le_sum (f:=fun i : OddPrime => i.val) (fun _ _ => Nat.zero_le _) hj
    exact unit j.property.1 (by omega) χ
  have e := (abs_norm_sub_norm_le ..).trans (H z hz)
  have norm_eq : ‖∏ j∈s,z j*localValue j.val (z j)‖=‖∏ j∈s,localValue j.val (z j)‖ := by
    simp only [prod_mul_distrib,norm_mul,norm_prod]
    rw [prod_congr rfl (g:=fun _ => (1:ℝ)) (fun t ht => hz t ht)]
    simp
  rw [norm_eq] at e
  rw [sample,@h inst χ,norm_mul,norm_mul,Complex.norm_ofNat,←mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
  change 4*|‖∏ t∈s,trunc t.val (z t) B‖-‖∏ t∈s,localValue t.val (z t)‖| ≤ ε
  linarith only [e]

theorem original (s : Finset OddPrime) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],|rms (p:=p) (finiteAmplitude s)-4*sqrt (blockEnergy s)|≤ε := by
  have h := ((ThetaFinitePhaseApproximation.limit s).sqrt.const_mul 4).eventually
    (Metric.ball_mem_nhds _ (show 0<ε/2 by positivity))
  obtain ⟨B,hB,hL⟩ := ((approximate s (show 0<ε/2 by positivity)).and h).exists
  filter_upwards [hB,sample_mean s B] with p hA hE
  intro inst
  have e := @hA inst
  rw [@hE inst,abs_sub_comm] at e
  have l : |4*sqrt (polyEnergy s B)-4*sqrt (blockEnergy s)|<ε/2 := hL
  exact (abs_sub_le _ _ _).trans (by linarith only [e,l])

#print axioms sample_mean
#print axioms approximate
#print axioms original
end
end Arxiv.«2501.03234».ThetaRationalProductMean
