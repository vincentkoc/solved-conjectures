import ThetaHardyPowerLawSymmetry
import ThetaDyadicLaw

/-! The full signed power law is identical in every reduced dyadic prime class. -/
noncomputable section
open Finset Filter Real Topology MeasureTheory
open scoped NNReal
namespace Arxiv.«2501.03234».ThetaHardyPowerDyadic
open ThetaDyadicLaw ThetaPeriodMeans ThetaConditionalRows ThetaNaturalPrimeMeans ThetaPrimeDensity
open ThetaHardyPowerPeriods ThetaHardyPowerPrimeLaw ThetaHardyPowerFunction
open ThetaExtremeHardyProgressions ThetaPrimeLaw ThetaProfiniteUnits ThetaSignedHardyPower

def pick (q r p : ℕ) : ℝ := if p%q=r then 1 else 0
lemma pick_period (q r : ℕ) : OnMod q (pick q r) := fun n => by simp [pick]
lemma selected (q r X : ℕ) (f : ℕ → ℝ) :
    (∑ p ∈ Nat.primesLE X, pick q r p*f p) = ∑ p ∈ primeSet (fun p => p%q=r) X,f p := by
  rw [primeSet,sum_filter]
  apply sum_congr rfl
  intro p _
  by_cases h : p%q=r <;> simp [pick,h]

lemma pick_mean (hAP : ProgressionMangoldt) {q r : ℕ} [NeZero q] (hr : r.Coprime q) (hlt : r<q) :
    unitMean q (pick q r)=1/(q.totient:ℝ) := by
  apply tendsto_nhds_unique (periodic_prime_mean hAP (pick_period q r))
  apply (class_prime_density hAP (NeZero.pos q) hr hlt).congr
  intro X
  have he := selected q r X (fun _ => (1:ℝ))
  simp only [mul_one,sum_const,nsmul_eq_mul] at he
  exact congrArg (·/(X.primeCounting:ℝ)) he.symm

lemma periodic_progression (hAP : ProgressionMangoldt) {q m r : ℕ} [NeZero q] [NeZero m]
    (hr : r.Coprime q) (hlt : r<q) (hc : q.Coprime m) {g : ℕ → ℝ} (hg : OnMod m g) :
    Tendsto (progressionMean q r g) atTop (𝓝 (unitMean m g)) := by
  let F (n : ℕ) := pick q r n*g n
  have hF : OnMod (q*m) F := fun n => congrArg₂ (·*·)
    (onMod_lift (Nat.dvd_mul_right q m) (pick_period q r) n) (onMod_lift (Nat.dvd_mul_left m q) hg n)
  have h := periodic_prime_mean hAP hF
  change Tendsto (primeMean F) atTop (𝓝 (unitMean (q*m) (fun p => pick q r p*g p))) at h
  rw [unitMean_mul hc (pick_period q r) hg,pick_mean hAP hr hlt] at h
  have hden := class_prime_density hAP (NeZero.pos q) hr hlt
  have hp : 0<1/(q.totient:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))
  have hh := h.div hden hp.ne'
  rw [mul_div_cancel_left₀ _ hp.ne'] at hh
  apply hh.congr'
  filter_upwards [hden.eventually_const_lt hp] with X hx
  simp only [Pi.div_apply,primeMean,F,selected,progressionMean]
  have hx' : 0<(↑(primeSet (fun p => p%q=r) X).card : ℝ)/(↑X.primeCounting : ℝ) := hx
  have hπ : (X.primeCounting : ℝ) ≠ 0 := by intro hz;rw [hz,div_zero] at hx';exact lt_irrefl _ hx'
  field_simp

lemma progression_close (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r.Coprime q) (hlt : r<q)
    {f g : ℕ → ℝ} {δ : ℝ} (hd : 0<δ) (hf : ∀ᶠ p : ℕ in atTop,p.Prime → |f p-g p|≤δ) :
    ∀ᶠ X : ℕ in atTop, |progressionMean q r f X-progressionMean q r g X| ≤ 2*δ := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  let s (X : ℕ) := primeSet (fun p => p%q=r) X
  let A := ∑ p ∈ range N, |f p-g p|
  have hc := class_prime_density hAP hq hr hlt
  have hpos : 0<1/(q.totient:ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr (Nat.totient_pos.mpr hq))
  have hpi : Tendsto (fun X : ℕ => (X.primeCounting : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting
  have hcount : Tendsto (fun X => ((s X).card : ℝ)) atTop atTop := by
    apply (Filter.Tendsto.pos_mul_atTop hpos hc hpi).congr'
    filter_upwards [hpi.eventually_gt_atTop 0] with X hX
    exact div_mul_cancel₀ _ (ne_of_gt hX)
  filter_upwards [(hcount.const_div_atTop A).eventually_lt_const hd,hcount.eventually_gt_atTop 0] with X hA hX
  change A/(↑(s X).card:ℝ)<δ at hA
  change 0 < ((s X).card : ℝ) at hX
  change |(∑ p ∈ s X,f p)/_ - (∑ p ∈ s X,g p)/_| ≤ _
  rw [← sub_div,abs_div,abs_of_pos hX,div_le_iff₀ hX,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  have h := sum_le_sum (s:=s X) (g:=fun p => (if p<N then |f p-g p| else 0)+δ)
    (fun p hp => by
      split_ifs with h
      · linarith
      · simp only [s,primeSet,mem_filter,Nat.mem_primesLE] at hp
        simpa using hN p (le_of_not_gt h) hp.1.2)
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul] at h
  have hfinite : ∑ p ∈ (s X).filter (·<N), |f p-g p| ≤ A := sum_le_sum_of_subset_of_nonneg
    (fun p hp => mem_range.mpr (mem_filter.mp hp).2) (fun _ _ _ => abs_nonneg _)
  linarith only [h,hfinite,(div_lt_iff₀ hX).mp hA]

theorem dyadic_test (hAP : ProgressionMangoldt) {k r : ℕ} (hr : r.Coprime (2^k)) (hlt : r<2^k)
    {d : ℝ} (hd : 0<d) {φ : ℝ → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    Tendsto (progressionMean (2^k) r (fun p => φ (moment p d))) atTop
      (𝓝 (∫ x, φ (markL1 hd x) ∂haar)) := by
  let q := 2^k
  have hq : 0<q := by dsimp [q];positivity
  let : NeZero q := ⟨hq.ne'⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let η := ε/(8*((K : ℝ)+1))
  have hη : 0<η := by dsimp [η];positivity
  obtain ⟨J,hJ⟩ := ThetaHardyPowerPeriods.uniform hd hη
  obtain ⟨H,hpos,hge,hunif⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop J).and (ThetaHardyPowerFunction.uniform hd hη))).exists
  let D := oddProduct H
  have hOdd := Nat.odd_iff.mpr (product_odd H)
  have hD : 0<D := hOdd.pos
  let : NeZero D := ⟨hD.ne'⟩
  let g (p : ℕ) := φ (periodic H d p)
  have hg : OnMod D g := fun n => congrArg φ (on_odd_period H d n)
  have hl := periodic_progression hAP (q:=q) hr hlt (hOdd.coprime_two_left.pow_left k) hg
  have hclose : ∀ᶠ p : ℕ in atTop,p.Prime → |φ (moment p d)-g p|≤((K:ℝ)+1)*η := by
    filter_upwards [hJ H hge hpos,eventually_ge_atTop 3] with p h hp hprime
    have he := h hprime (hprime.eq_two_or_odd.resolve_left (by omega))
    exact (hφ.dist_le_mul ..).trans (mul_le_mul (by linarith) he.le (abs_nonneg _) (by positivity))
  have hnum := progression_close hAP hq hr hlt (by positivity : 0<((K:ℝ)+1)*η) hclose
  have heq : ∫ x, φ (cylinder H (periodic H d) x) ∂haar = unitMean D g := by
    change (∫ x, cylinder H g x ∂haar)=_
    rw [integral_cylinder]
    let P := D*H.factorial
    let : NeZero H.factorial := ⟨(Nat.factorial_pos _).ne'⟩
    let : NeZero P := ⟨Nat.mul_ne_zero hD.ne' (Nat.factorial_pos _).ne'⟩
    have hfac : OnMod H.factorial g := fun n => congrArg φ (factorial_period H d n)
    exact (unitMean_lift (P:=P) (dvd_mul_left H.factorial D) hfac).symm.trans
      (unitMean_lift (P:=P) (dvd_mul_right D _) hg)
  have lhs : Integrable (fun x : G => φ (mark d x)) haar := (hφ.continuous.comp (continuous_mark hd)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have rhs : Integrable (fun x : G => φ (cylinder H (periodic H d) x)) haar := (hφ.continuous.comp (continuous_cylinder H (periodic H d))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ha : |(∫ x, φ (mark d x) ∂haar)-unitMean D g| ≤ ((K:ℝ)+1)*η := by
    rw [← heq,← integral_sub (μ:=haar) lhs rhs]
    apply (abs_integral_le_integral_abs).trans
    have hw (x : G) : |φ (mark d x)-φ (cylinder H (periodic H d) x)| ≤ ((K:ℝ)+1)*η :=
      (hφ.dist_le_mul ..).trans (mul_le_mul (by linarith) (hunif x).le (abs_nonneg _) (by positivity))
    simpa using integral_mono_of_nonneg (μ:=haar) (ae_of_all _ (fun _ => abs_nonneg _))
      (integrable_const _) (ae_of_all _ hw)
  have hae : (∫ x, φ (markL1 hd x) ∂haar)= ∫ x, φ (mark d x) ∂haar :=
    integral_congr_ae ((markIntegrable hd).coeFn_toL1.fun_comp φ)
  have hscale : ((K:ℝ)+1)*η=ε/8 := by dsimp [η];field_simp
  filter_upwards [(Metric.tendsto_nhds.mp hl (ε/4) (by positivity)),hnum] with X he hh
  rw [Real.dist_eq,hae]
  rw [Real.dist_eq] at he
  have htri₁ := abs_sub_le (progressionMean q r (fun p => φ (moment p d)) X) (progressionMean q r g X) (unitMean D g)
  have htri₂ := abs_sub_le (progressionMean q r (fun p => φ (moment p d)) X) (unitMean D g) (∫ x, φ (mark d x) ∂haar)
  rw [abs_sub_comm (unitMean D g)] at htri₂
  rw [hscale] at ha
  rw [hscale] at hh
  change |progressionMean q r (fun p => φ (moment p d)) X-∫ x, φ (mark d x) ∂haar|<ε
  change |progressionMean q r g X-unitMean D g|<ε/4 at he
  linarith only [hh,he,ha,htri₁,htri₂,hε]

theorem dyadic_law (hAP : ProgressionMangoldt) {k r : ℕ} (hr : r.Coprime (2^k)) (hlt : r<2^k)
    {d : ℝ} (hd : 0<d) : Tendsto (progressionLaw (2^k) r (fun p => moment p d)) atTop
      (𝓝 (haarLaw (markL1 hd))) := by
  apply tendsto_iff_forall_lipschitz_integral_tendsto.mpr
  intro φ _ ⟨K,hφ⟩
  rw [haarLaw_integral _ hφ.continuous]
  apply (dyadic_test hAP hr hlt hd hφ).congr'
  filter_upwards [class_nonempty hAP (by positivity) hr hlt] with X hX
  exact (progression_integral hX _ hφ.continuous.measurable).symm

#print axioms dyadic_law
#print axioms dyadic_test
#print axioms periodic_progression
#print axioms progression_close
end Arxiv.«2501.03234».ThetaHardyPowerDyadic
