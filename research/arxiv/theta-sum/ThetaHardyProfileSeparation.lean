import ThetaHardyPrimeBits
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-! Two independent profinite units almost surely disagree at a prime coefficient. -/
noncomputable section
open MeasureTheory Finset Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyProfileSeparation
open ThetaHardyPrimeBits ThetaProfiniteUnits

def prime (n : ℕ) := Nat.nth Nat.Prime (n+1)
lemma isPrime (n : ℕ) : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
lemma inc : StrictMono prime := fun _ _ h => Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
lemma odd (n : ℕ) : prime n%2=1 := by
  apply (isPrime n).mod_two_eq_one_iff_ne_two.mpr
  have h := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0<n+1 by omega)
  simpa [prime] using h.ne'

def sign (n : ℕ) := bit (prime n)
def score (n : ℕ) (y x : G) := ∑ i ∈ range n, sign i y * sign i x
def fiber (y : G) := {x : G | ∀ n, sign n x=sign n y}

lemma con (n : ℕ) : Continuous (sign n) := continuous_bit _
lemma conScore (n : ℕ) (y : G) : Continuous (score n y) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (con i))
lemma intg {f : G → ℝ} (h : Continuous f) : Integrable f haar :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
lemma orth {i j : ℕ} (h : i<j) : (∫ x, sign i x*sign j x ∂haar)=0 :=
  orthogonal_lt (isPrime i).pos (inc h) (isPrime j) (odd j)

lemma cross (n : ℕ) (y : G) : (∫ x, score n y x*sign n x ∂haar)=0 := by
  simp only [score,sum_mul]
  simp_rw [mul_assoc]
  rw [integral_finsetSum (f:=fun i x => sign i y*(sign i x*sign n x)) _ (fun i _ => (intg ((con i).mul (con n))).const_mul _)]
  simp only [integral_const_mul]
  exact sum_eq_zero (fun i hi => by rw [orth (mem_range.mp hi),mul_zero])

lemma variance (n : ℕ) (y : G) : (∫ x, score n y x ^ 2 ∂haar)=(n:ℝ) := by
  induction n with
  | zero => simp [score]
  | succ n ih =>
    have shift (x : G) : score (n+1) y x ^ 2=score n y x ^ 2+
        (2*sign n y)*(score n y x*sign n x)+1 := by
      rw [show score (n+1) y x=score n y x+sign n y*sign n x from sum_range_succ ..]
      have h := square (prime n) y
      have h' := square (prime n) x
      change sign n y^2=1 at h
      change sign n x^2=1 at h'
      linear_combination (sign n x)^2*h+h'
    simp_rw [shift]
    have ha : Integrable (fun x => score n y x^2) haar := intg ((conScore n y).pow 2)
    have hb : Integrable (fun x => (2*sign n y)*(score n y x*sign n x)) haar := (intg ((conScore n y).mul (con n))).const_mul (2*sign n y)
    have hc : Integrable (fun x => score n y x^2+(2*sign n y)*(score n y x*sign n x)) haar := ha.add hb
    rw [integral_add hc (integrable_const _),integral_add ha hb,ih,integral_const_mul,cross]
    simp

lemma meas (y : G) : MeasurableSet (fiber y) := by
  change MeasurableSet {x : G | ∀ n,sign n x=sign n y}
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter (fun n => measurableSet_eq_fun (con n).measurable measurable_const)

lemma fixed_null (y : G) : haar (fiber y)=0 := by
  have bound (n : ℕ) : (n:ℝ)^2 * haar.real (fiber y)≤n := by
    let f := (fiber y).indicator (fun _ => (1:ℝ))
    have H (x : G) : (n:ℝ)^2*f x ≤ score n y x ^2 := by
      by_cases hx : x∈fiber y
      · rw [show f x=1 from Set.indicator_of_mem hx _,mul_one]
        have wt (i : ℕ) : sign i y*sign i x=1 := by
          rw [show sign i x=sign i y from hx i,← sq]
          exact square _ _
        simp [score,wt]
      · simp [f,hx,sq_nonneg]
    have h := integral_mono (((integrable_const (1:ℝ)).indicator (meas y)).const_mul ((n:ℝ)^2))
      (intg ((conScore n y).pow 2)) H
    rw [integral_const_mul] at h
    change (n:ℝ)^2 * (∫ x, f x ∂haar) ≤ (∫ x, score n y x^2 ∂haar) at h
    have mass : (∫ x,f x ∂haar)=haar.real (fiber y) := integral_indicator_one (meas y)
    rwa [mass,variance] at h
  by_contra hn
  have hpos : 0<haar.real (fiber y) := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/haar.real (fiber y))
  have hnpos : (0:ℝ)<n := (one_div_pos.mpr hpos).trans hn'
  have big := (div_lt_iff₀ hpos).mp hn'
  have := mul_lt_mul_of_pos_left big hnpos
  nlinarith [bound n]

theorem pair_distinct : ∀ᵐ z : G × G ∂haar.prod haar, ∃ n, sign n z.2≠sign n z.1 := by
  rw [ae_iff]
  simp only [not_exists,not_not]
  apply Measure.measure_prod_null_of_ae_null
  · simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter (fun n =>
      measurableSet_eq_fun ((con n).measurable.comp measurable_snd) ((con n).measurable.comp measurable_fst))
  · exact Filter.Eventually.of_forall fixed_null

#print axioms pair_distinct
#print axioms variance
#print axioms fixed_null
end Arxiv.«2501.03234».ThetaHardyProfileSeparation
