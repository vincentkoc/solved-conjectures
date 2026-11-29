import ThetaPrimeCoordinateCoupling
import ThetaHaarAtomMarkers

/-! An atom can only contribute to a bounded covariance witness when its coupled copy leaves the atom. -/
namespace Arxiv.«2501.03234».ThetaMarkedCovariance
open Filter Topology MeasureTheory Set ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeAmplitudeLimit ThetaPrimeCoordinateCoupling ThetaHaarAtomMarkers
noncomputable section

def departure (F : G →₁[haar] ℝ) (s : Finset ℝ) (p : ℕ) := {x : G | F x∈s ∧ F x≠moved F p x}

theorem negligible (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) (s : Finset ℝ) :
    Tendsto (fun p => haar.real (departure F s p)) primes (𝓝 0) := by
  classical
  have H := tendsto_finsetSum s (fun a _ => ThetaCoupledAtomBound.single (marginal F) (fun _ hr => near hAP hF hr) a)
  simp only [Finset.sum_const_zero] at H
  apply squeeze_zero (fun _ => measureReal_nonneg) _ H;intro p
  apply (measureReal_mono (μ:=haar) (s₂:=⋃ a∈s,ThetaCoupledAtomBound.moved (fun x => F x) (moved F p) a) ?_ (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le ..)
  rintro x ⟨hx,ne⟩;exact mem_iUnion₂.mpr ⟨F x,hx,rfl,ne⟩

theorem split {F : G →₁[haar] ℝ} (s : Finset ℝ) (p : ℕ) {Z W : G → ℝ} {k M a t : ℝ}
    (ha : 0 < a) (ht : 0 < t) (wd : ∀ x,W x=k*(F x-moved F p x))
    (bd : ∀ x,|Z x| ≤ M) (IQ : Integrable (fun x => W x*Z x) haar)
    (I : Integrable (fun x => W x^2) haar) (J : Integrable (fun x => marker F s x*Z x^2) haar) :
    (∫ x,W x*Z x ∂haar) ≤ (a/4+t)*(∫ x,W x^2 ∂haar)+(∫ x,marker F s x*Z x^2 ∂haar)/a+
      (M^2/(4*t))*haar.real (departure F s p) := by
  let D := (departure F s p).indicator (fun _ => (1:ℝ))
  have mf := (Lp.stronglyMeasurable F).measurable
  have hs : MeasurableSet (departure F s p) := (mf s.measurableSet).inter
    ((measurableSet_eq_fun mf (mf.comp (measurable_const_mul (translation p)))).compl)
  have ID : Integrable D haar := (integrable_const _).indicator hs
  have square (x b d : ℝ) (h : 0 < d) : x*b ≤ d/4*x^2+b^2/d := by
    rw [←sub_le_iff_le_add']
    apply (le_div_iff₀ h).mpr
    nlinarith only [sq_nonneg (d*x/2-b)]
  have pt (x : G) : W x*Z x ≤ (a/4+t)*W x^2+(marker F s x*Z x^2)/a+(M^2/(4*t))*D x := by
    have pos := sq_nonneg (W x)
    by_cases h : F x∈s
    · have e : marker F s x=0 := by simp [marker,h]
      rw [e,zero_mul,zero_div,add_zero]
      by_cases eq : F x=moved F p x
      · simp [wd,eq,D,departure]
      · have eq' : D x=1 := indicator_of_mem (show x∈departure F s p from ⟨h,eq⟩) _
        rw [eq',mul_one]
        have bb : Z x^2 ≤ M^2 := by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (bd x) 2
        have B := div_le_div_of_nonneg_right bb (show 0 ≤ 4*t by positivity)
        have C := square (W x) (Z x) (4*t) (by positivity)
        linarith only [C,B,mul_nonneg ha.le pos]
    · have e : marker F s x=1 := by simp [marker,h]
      have d : D x=0 := indicator_of_notMem (fun hd => h hd.1) _
      rw [e,one_mul,d,mul_zero,add_zero]
      linarith only [square (W x) (Z x) a ha,mul_nonneg ht.le pos]
  have A := I.const_mul (a/4+t)
  have B := J.div_const a
  have C := ID.const_mul (M^2/(4*t))
  have AB : Integrable (fun x => (a/4+t)*W x^2+(marker F s x*Z x^2)/a) haar := A.add B
  have H := integral_mono IQ (AB.add C) pt
  simp only [Pi.add_apply] at H
  rw [integral_add AB C,integral_add A B,integral_const_mul,integral_div,integral_const_mul,show (∫ x,D x ∂haar)=_ from integral_indicator_one hs] at H
  exact H

#print axioms negligible
#print axioms split
end
end Arxiv.«2501.03234».ThetaMarkedCovariance
