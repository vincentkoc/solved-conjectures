import ThetaHorizontalShellDecay
import ThetaProfiniteUnits
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! A Haar-random compatible unit has only finitely many exceptional horizontal shells. -/
namespace Arxiv.«2501.03234».ThetaHorizontalHaarObstruction
open Finset Filter MeasureTheory ThetaProfiniteUnits ThetaHorizontalCommonPeriod
open ThetaHorizontalShellSignal ThetaHorizontalShellDecay
open scoped Topology
noncomputable section

local instance (n : ℕ) : NeZero n.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def modUnit (L : ℕ) [NeZero L] : G →* (ZMod L)ˣ :=
  (ZMod.unitsMap (Nat.dvd_factorial (NeZero.pos L) le_rfl)).comp (projection L)

theorem continuous_modUnit (L : ℕ) [NeZero L] : Continuous (modUnit L) :=
  (continuous_of_discreteTopology : Continuous (ZMod.unitsMap (Nat.dvd_factorial (NeZero.pos L) (le_refl L)))).comp (continuous_projection L)

theorem uniform (L : ℕ) [NeZero L] (F : (ZMod L)ˣ → ℝ) :
    (∫ x,F (modUnit L x) ∂haar)=(∑ v : (ZMod L)ˣ,F v)/L.totient := by
  have hsur : Function.Surjective (modUnit L) :=
    (ZMod.unitsMap_surjective _).comp (projection_surjective L)
  have hc (v : (ZMod L)ˣ) : Continuous (fun x : G => F (v*modUnit L x)) :=
    (continuous_of_discreteTopology : Continuous (fun u : (ZMod L)ˣ => F (v*u))).comp (continuous_modUnit L)
  have hi (v : (ZMod L)ˣ) : (∫ x,F (v*modUnit L x) ∂haar)=∫ x,F (modUnit L x) ∂haar := by
    obtain ⟨y,rfl⟩ := hsur v
    simp only [←map_mul]
    exact integral_mul_left_eq_self (fun x => F (modUnit L x)) y
  have hs (x : G) : (∑ v : (ZMod L)ˣ,F (v*modUnit L x))=∑ v : (ZMod L)ˣ,F v :=
    Fintype.sum_bijective (fun v : (ZMod L)ˣ => v*modUnit L x) (Equiv.mulRight _).bijective _ _ (fun _ => rfl)
  have H := integral_finsetSum (μ:=haar) univ (f:=fun v (x : G) => F (v*modUnit L x))
    (fun v _ => (hc v).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  simp only [hs,hi,integral_const,probReal_univ,one_smul,sum_const,card_univ,nsmul_eq_mul,
    ZMod.card_units_eq_totient] at H
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos L)).ne')).mpr
  simpa only [mul_comm] using H.symm

def event (k : ℕ) : Set G := (modUnit (period (2*2^k))) ⁻¹' (classes k:Set _)

theorem mass (k : ℕ) : haar (event k)=ENNReal.ofReal (fraction k) := by
  let L := period (2*2^k)
  let f (u : (ZMod L)ˣ) := if u∈classes k then (1:ℝ) else 0
  have hm : MeasurableSet (event k) := (isOpen_discrete ((classes k):Set (ZMod L)ˣ)).preimage (continuous_modUnit L) |>.measurableSet
  have hi : ∫ x,f (modUnit L x) ∂haar=haar.real (event k) := by
    have he (x : G) : f (modUnit L x)=(event k).indicator (fun _ => (1:ℝ)) x := by
      by_cases hx : modUnit L x∈classes k
      · exact (if_pos hx).trans (Set.indicator_of_mem (show x∈event k from hx) (fun _ : G => (1:ℝ))).symm
      · exact (if_neg hx).trans (Set.indicator_of_notMem (show x∉event k from hx) (fun _ : G => (1:ℝ))).symm
    simp_rw [he]
    rw [integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one]
  have hs : (∑ v : (ZMod L)ˣ,f v)=(classes k).card := by simp [f]
  rw [uniform,hs] at hi
  change haar (event k)=ENNReal.ofReal (((classes k).card:ℝ)/L.totient)
  rw [hi,MeasureTheory.ofReal_measureReal]

theorem summable_fraction : Summable fraction := by
  let r := (2:ℝ)^(-(1/2):ℝ)
  have hr : r<1 := by
    rw [show (1:ℝ)=(2:ℝ)^(0:ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  apply Summable.of_norm_bounded_eventually (g:=fun k : ℕ => r^k) (summable_geometric_of_lt_one (by dsimp [r];positivity) hr)
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [decay (by norm_num : (0:ℝ)<1/2)] with k h
  rw [Real.norm_of_nonneg (by unfold fraction;positivity)]
  apply h.trans_eq
  rw [show (-1+1/2:ℝ)=-(1/2) by norm_num]
  dsimp [r]
  rw [←Real.rpow_natCast (2:ℝ) k,←Real.rpow_mul (by norm_num : (0:ℝ)≤2),mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ)≤2),Real.rpow_natCast]

theorem finite_ae : ∀ᵐ x ∂haar,{k | x∈event k}.Finite := by
  apply ae_finite_setOfPred_mem
  simp_rw [mass]
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun k => by unfold fraction;positivity) summable_fraction]
  exact ENNReal.ofReal_ne_top

#print axioms mass
#print axioms finite_ae
end
end Arxiv.«2501.03234».ThetaHorizontalHaarObstruction
