import ThetaDiagonalMomentExpansion
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Powers and a finite Bernoulli-model polynomial replace the cotangent moment integral. -/
namespace Arxiv.«2501.03234».ThetaDiagonalMomentPolynomial
open Real Set Finset Filter MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit
open ThetaDiagonalMomentExpansion ThetaOddDilatedMoments
open scoped Topology Interval
noncomputable section

def poly (K : ℕ) (x : ℝ) := ∑ s∈range K,factor s*x^(2*s+1)
def integrand (r K : ℕ) (x : ℝ) := L*x^(2*r)-∑ s∈range K,factor s*x^(2*r+2*s+2)
def approx (r K : ℕ) := L/(2*(r:ℝ)+1)-∑ s∈range K,factor s/(2*(r:ℝ)+2*(s:ℝ)+3)

theorem poly_eq (K : ℕ) (x : ℝ) : poly K x=ThetaCotangentDefectPolynomial.model (x/2) K/π := by
  unfold poly ThetaCotangentDefectPolynomial.model
  rw [Finset.sum_div];apply sum_congr rfl;intro s _
  dsimp [factor];rw [div_pow];ring

theorem kernel_error (K : ℕ) {x : ℝ} (hx : 0<x) (h₁ : x≤1) :
    0≤L/x-kernel x-poly K x ∧ L/x-kernel x-poly K x≤(1/4:ℝ)^K*(L/x-kernel x) := by
  have H := ThetaCotangentDefectPolynomial.uniform (z:=x/2) (by positivity) (by linarith) K
  have he : L/x-kernel x=ThetaCotangentDefectSeries.defect (x/2)/π := by
    unfold L kernel ThetaCotangentDefectSeries.defect
    rw [min_eq_left h₁,show π*(x/2)=π*x/2 by ring];field_simp
  rw [he,poly_eq,←sub_div]
  exact ⟨div_nonneg H.1 pi_pos.le,(div_le_div_of_nonneg_right H.2 pi_pos.le).trans_eq (by ring)⟩

theorem bound_pt (r K : ℕ) {x : ℝ} (hx : 0<x) (h₁ : x≤1) :
    0≤ integrand r K x-monomial r x ∧ integrand r K x-monomial r x≤(1/4:ℝ)^K*L := by
  have H := kernel_error K hx h₁
  have hp := pow_nonneg hx.le (2*r+1)
  have he : integrand r K x-monomial r x=x^(2*r+1)*(L/x-kernel x-poly K x) := by
    have hs : x^(2*r+1)*poly K x=∑ s∈range K,factor s*x^(2*r+2*s+2) := by
      rw [poly,mul_sum];apply sum_congr rfl;intro s _
      rw [show 2*r+2*s+2=(2*r+1)+(2*s+1) by omega,pow_add];ring
    rw [integrand,monomial,mul_sub,mul_sub,hs,show x^(2*r+1)*(L/x)=L*x^(2*r) by rw [pow_succ];field_simp]
    ring
  rw [he]
  refine ⟨mul_nonneg hp H.1,?_⟩
  apply (mul_le_mul_of_nonneg_left H.2 hp).trans
  have hq : 0≤(1/4:ℝ)^K := by positivity
  have hL : 0<L := by dsimp [L];positivity
  have h := mul_le_mul_of_nonneg_left (sub_le_self (L/x) (kernel_nonneg hx)) (mul_nonneg hp hq)
  calc
    _ ≤ (x^(2*r+1)*(1/4:ℝ)^K)*(L/x) := (le_of_eq (by ring)).trans h
    _ = (1/4:ℝ)^K*(x^(2*r)*L) := by rw [pow_succ];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hL.le (pow_le_one₀ hx.le h₁)) hq

private theorem int_power (n : ℕ) :
    (∫ x in Set.Ioc (0:ℝ) 1,x^n)=1/((n:ℝ)+1) := by
  rw [←intervalIntegral.integral_of_le zero_le_one,integral_pow];simp

theorem integral_poly (r K : ℕ) :
    (∫ x in Set.Ioc (0:ℝ) 1,integrand r K x)=approx r K := by
  let I := Set.Ioc (0:ℝ) 1
  have hpow (n : ℕ) : IntegrableOn (fun x : ℝ => x^n) I := by
    exact ((continuous_id.pow n).intervalIntegrable (μ:=volume) 0 1).1
  have hI (s : ℕ) := (hpow (2*r+2*s+2)).const_mul (factor s)
  unfold integrand approx
  rw [integral_sub ((hpow (2*r)).const_mul L) (integrable_finsetSum _ (fun s _ => hI s)),
    integral_const_mul,integral_finsetSum _ (fun s _ => hI s),int_power]
  dsimp only [I]
  simp only [integral_const_mul,int_power]
  push_cast
  congr 1
  · ring
  · apply sum_congr rfl;intro s _;ring

theorem error (r K : ℕ) :
    0≤approx r K-moment r ∧ approx r K-moment r≤(1/4:ℝ)^K*L := by
  let I := Set.Ioc (0:ℝ) 1
  have hs : I⊆Set.Ioi (0:ℝ) := fun _ hx => hx.1
  have he : moment r=∫ x in I,monomial r x := by
    unfold moment
    have h : (∫ x in Set.Ioi 0,monomial r x)=∫ x in Set.Ioi 0,I.indicator (monomial r) x := by
      apply setIntegral_congr_fun measurableSet_Ioi;intro x hx
      by_cases hxI : x∈I
      · simp [hxI]
      · have hh : 1≤x := by by_contra! hh;exact hxI ⟨hx,hh.le⟩
        rw [Set.indicator_of_notMem hxI,monomial,vanishes hh,mul_zero]
    rw [h,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs]
  have hi : IntegrableOn (integrand r K) I :=
    (show Continuous (integrand r K) by unfold integrand;fun_prop).intervalIntegrable (μ:=volume) 0 1 |>.1
  have hm := (ThetaOddDilatedMoments.integrable r).mono_set hs
  let D := fun x => integrand r K x-monomial r x
  have h₀ : 0≤∫ x in I,D x := setIntegral_nonneg measurableSet_Ioc (fun x hx => (bound_pt r K hx.1 hx.2).1)
  have hsize : (∫ x in I,D x)≤∫ _x in I,(1/4:ℝ)^K*L := by
    apply setIntegral_mono_on (hi.sub hm) (integrableOn_const (by dsimp [I];rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)) measurableSet_Ioc
    intro x hx;exact (bound_pt r K hx.1 hx.2).2
  have hD : (∫ x in I,D x)=approx r K-moment r := by rw [he,←integral_poly,←integral_sub hi hm]
  rw [hD] at h₀ hsize
  have hv : (∫ _x in I,(1/4:ℝ)^K*L)=(1/4:ℝ)^K*L := by
    rw [setIntegral_const];dsimp [I];rw [Real.volume_real_Ioc_of_le zero_le_one];simp
  exact ⟨h₀,hsize.trans_eq hv⟩

#print axioms integral_poly
#print axioms error
end
end Arxiv.«2501.03234».ThetaDiagonalMomentPolynomial
