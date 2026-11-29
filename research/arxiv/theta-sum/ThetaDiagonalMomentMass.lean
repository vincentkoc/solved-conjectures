import ThetaOuterCotangentMass
import ThetaCotangentMomentBounds

/-! Explicit termwise mass bounds from the first cotangent moment. -/
namespace Arxiv.«2501.03234».ThetaDiagonalMomentMass
open Filter Set Finset Real MeasureTheory ThetaDiagonalProfile ThetaAllMultiplesProfile ThetaDiagonalOuterDeficit
open ThetaOuterCotangentMass ThetaDivisibleDiagonal
open scoped Topology Interval
noncomputable section

theorem individual (k : ℕ) :
    log 2/(3*(u k)^2)≤ mass k ∧ mass k≤log 2/(2*(u k)^2) := by
  have hu : 0<u k := by dsimp [u];positivity
  have hu' : 1≤u k := by dsimp [u];linarith only [Nat.cast_nonneg k (α:=ℝ)]
  let a := 1/u k
  let I := Set.Ioc 0 a
  let m := fun x : ℝ => (π*x/2)*kernel (u k*x)
  have ha : 0<a := by dsimp [a];positivity
  have hs : I⊆Ioi 0 := fun _ hx => hx.1
  have hreal : mass k=∫ x in I,piece k x := by
    unfold mass
    have he : (∫ x in Ioi 0,piece k x)=∫ x in Ioi 0,I.indicator (piece k) x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx;by_cases h : x∈I
      · simp [h]
      · have hlt : a<x := by
          by_contra! hle;exact h ⟨hx,hle⟩
        have hh := (div_lt_iff₀ hu).mp hlt
        rw [indicator_of_notMem h,piece,vanishes (by linarith only [hh] : 1≤u k*x),mul_zero]
    rw [he,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr hs]
  have hmoment : (∫ x in I,m x)=log 2/(u k)^2 := by
    have he := ThetaCotangentMomentBounds.scaled_moment hu
    rw [intervalIntegral.integral_of_le ha.le] at he;exact he
  have hmeas : ContinuousOn m I := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.mul (by fun_prop)
    exact (regular (mul_pos hu hx.1)).comp (continuousAt_const.mul continuousAt_id)
  have hm : IntegrableOn m I := by
    apply (integrableOn_const (C:=1/u k) (by dsimp [I];rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).mono' (hmeas.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet I)] with x hx
    have hx' := hx.1
    have h0 := kernel_nonneg (mul_pos hu hx')
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) h0 : 0≤ m x)]
    apply (mul_le_mul_of_nonneg_left (kernel_upper (mul_pos hu hx')) (show 0≤π*x/2 by positivity)).trans_eq
    dsimp [L];field_simp
  have hp : IntegrableOn (piece k) I := by
    have hh : ContinuousOn (piece k) I := by
      intro x hx;apply ContinuousAt.continuousWithinAt
      exact ((continuousAt_const.div continuousAt_id hx.1.ne').sub (regular hx.1)).mul
        ((regular (mul_pos hu hx.1)).comp (continuousAt_const.mul continuousAt_id))
    apply (integrableOn_const (C:=1/(2*u k)) (by dsimp [I];rw [Real.volume_Ioc];exact ENNReal.ofReal_ne_top)).mono' (hh.aestronglyMeasurable measurableSet_Ioc)
    filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc : MeasurableSet I)] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (compare k hx.1).1]
    have H := (compare k hx.1).2
    rw [major,Set.indicator_of_mem (show x∈Set.Ioc 0 (1/u k) from hx)] at H
    exact H
  have cmp (x : ℝ) (hx : x∈I) : 1/3*m x≤piece k x ∧ piece k x≤1/2*m x := by
    have hux := (le_div_iff₀ hu).mp hx.2
    have hx1 : x≤1 := by nlinarith only [hux,mul_le_mul_of_nonneg_right hu' hx.1.le]
    let y := π*x/2
    have hy : 0<y := by dsimp [y];positivity [hx.1]
    have hy' : y≤π/2 := by dsimp [y];nlinarith only [mul_le_mul_of_nonneg_left hx1 pi_pos.le]
    have HC := ThetaCotangentMomentBounds.comparison hy hy'
    have he : L/x-kernel x=y⁻¹-cos y/sin y := by
      unfold kernel;rw [min_eq_left hx1];dsimp [y,L];rw [inv_div];ring
    rw [piece,he]
    have hn := kernel_nonneg (mul_pos hu hx.1)
    exact ⟨le_trans (by dsimp [m,y];ring_nf;exact le_rfl) (mul_le_mul_of_nonneg_right HC.1 hn),
      (mul_le_mul_of_nonneg_right HC.2 hn).trans_eq (by dsimp [m,y];ring)⟩
  have hlow := setIntegral_mono_on (hm.const_mul (1/3)) hp (measurableSet_Ioc : MeasurableSet I) (fun x hx => (cmp x hx).1)
  have hhigh := setIntegral_mono_on hp (hm.const_mul (1/2)) (measurableSet_Ioc : MeasurableSet I) (fun x hx => (cmp x hx).2)
  rw [integral_const_mul,hmoment] at hlow hhigh
  rw [hreal];exact ⟨le_trans (le_of_eq (by ring)) hlow,hhigh.trans_eq (by ring)⟩

theorem total : π^2*log 2/24≤(∫ x in Ioi 0,loss x) ∧ (∫ x in Ioi 0,loss x)≤π^2*log 2/16 := by
  obtain ⟨h,_⟩ := ThetaOuterCotangentMass.series
  have H (b : ℝ) : HasSum (fun k : ℕ => log 2/(b*(u k)^2)) (log 2/b*(π^2/8)) :=
    (odd_reciprocal_square.mul_left (log 2/b)).congr_fun (fun k => by dsimp [u];simp only [div_eq_mul_inv,mul_inv_rev];ring)
  rw [←h.tsum_eq]
  have hL := (H 3).summable.tsum_le_tsum (fun k => (individual k).1) h.summable
  have hU := h.summable.tsum_le_tsum (fun k => (individual k).2) (H 2).summable
  rw [(H 3).tsum_eq] at hL;rw [(H 2).tsum_eq] at hU
  exact ⟨le_trans (le_of_eq (by ring)) hL,hU.trans_eq (by ring)⟩

#print axioms individual
#print axioms total
end
end Arxiv.«2501.03234».ThetaDiagonalMomentMass
