import HosoyaShiftedPrimeBands
import HosoyaShiftedMeshBudget
import HosoyaShiftedIncidencePartition

/-! The large-prime contribution to the mean, uniformly for offsets up to √x. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Real Topology CunninghamChain.OrbitMoments
open CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def distributionError (x : ℕ) : ℝ := ∑ m∈Icc 1 ⌊(x:ℝ)^(1/4:ℝ)⌋₊, E x m

theorem distributionError_limit (bv : BombieriVinogradov) :
    Tendsto (fun x => distributionError x/x.primeCounting) atTop (𝓝 0) := by
  simpa only [pow_zero,one_mul,distributionError] using relative_discrepancy bv 0

def noiseConstant (d : ℕ) : ℝ := largeConstant d + 4*((d:ℝ)+1)

theorem tail_estimate : ∀ᶠ K : ℕ in atTop,∀ (x c r d : ℕ), c≤x → r≤x.sqrt → 0<d → 64≤ mesh x →
    (tailCount x c r d (K^2):ℝ) ≤
      ((d:ℝ)+1)*(x.primeCounting*rankTail K+distributionError x)+
      noiseConstant d*(((x:ℝ)+1)/(mesh x:ℝ)) := by
  filter_upwards [small_incidence] with K small
  intro x c r d hc hr dp ht
  let t := mesh x
  have t1 : 1≤t := by dsimp [t];omega
  have tp : (0:ℝ)<(t:ℝ) := by exact_mod_cast t1
  have s := small x c r d (t^2) (smallBases (t^2) (K^2)) dp (fun q h =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have m := middle_incidence x c r d t (t^12) (middleBases (t^2) (t^12)) dp ht (fun q h =>
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2,(Nat.mem_primesLE.mp (mem_filter.mp h).1).1⟩)
  have g := mesh_large x c r d hc hr (by omega)
  have le := split_tail x c r d (K^2) (t^2) (t^12)
  have gr : (∑ p∈x.primesLE,(((commonPrimes c r d p).filter (t^12<·)).card:ℝ))≤
      (largeConstant d:ℝ)*(t:ℝ)^12 := by exact_mod_cast g
  have err : (∑ n∈Icc 1 (t^2*t^2),E x n)≤distributionError x :=
    sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (mesh_level x)) (fun n hn _ => E_nonneg x n (mem_Icc.mp hn).1)
  have b0 := mesh_budget t1 (j:=0) (by decide)
  have b2 := mesh_budget t1 (j:=2) (by decide)
  have b12 := mesh_budget t1 (j:=12) (by decide)
  simp only [pow_zero] at b0
  change (t:ℝ)^2≤_ at b2
  change (t:ℝ)^12≤_ at b12
  push_cast at s m
  have mid : (d:ℝ)*(x+1)*(13/(6*(t:ℝ)))≤(3*(d:ℝ))*(((x:ℝ)+1)/t) := by
    field_simp [tp.ne']
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (Nat.cast_nonneg (α:=ℝ) x)]
  have a := (le.trans (add_le_add (add_le_add s m) gr))
  dsimp only [noiseConstant]
  nlinarith only [a,mul_le_mul_of_nonneg_left (add_le_add err b2) (by positivity : 0≤(d:ℝ)+1),
    mid,b12,b0,mul_le_mul_of_nonneg_left b12 (Nat.cast_nonneg (α:=ℝ) (largeConstant d))]

theorem rankTail_limit : Tendsto rankTail atTop (𝓝 0) := by
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have a : Tendsto (fun K : ℕ => 2/(K:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop top
  have b := (isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp top
  change Tendsto (fun K : ℕ => (2*exp 4)*(40*(2+log K)/K)) atTop (𝓝 0)
  simpa [add_div,mul_div_assoc,Function.comp_def] using
    (((a.add b).const_mul 40).const_mul (2*exp 4))

theorem uniform_tail_of_bv (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ x : ℕ in atTop, ∀ r≤x.sqrt,
      (tailCount x c r d (K^2):ℝ)/x.primeCounting < ε := by
  have l := (distributionError_limit bv).const_mul ((d:ℝ)+1) |>.add (mesh_error.const_mul (noiseConstant d))
  simp only [mul_zero,add_zero] at l
  have a := rankTail_limit.const_mul ((d:ℝ)+1)
  rw [mul_zero] at a
  filter_upwards [tail_estimate,a.eventually_lt_const (by linarith : (0:ℝ)<ε/2)] with K estimate rank
  filter_upwards [l.eventually_lt_const (by linarith : (0:ℝ)<ε/2),mesh_top.eventually_ge_atTop 64,
    eventually_ge_atTop c,eventually_ge_atTop 2] with x sm ht hc hx
  intro r hr
  have pp : 0<(x.primeCounting:ℝ) := by
    exact_mod_cast (Nat.pos_of_ne_zero fun eq => by have := Nat.primeCounting_eq_zero_iff.mp eq;omega)
  have up := div_le_div_of_nonneg_right (estimate x c r d hc hr dp ht) pp.le
  change ((d:ℝ)+1)*(distributionError x/x.primeCounting)+noiseConstant d*((((x:ℝ)+1)/(mesh x:ℝ))/x.primeCounting)<ε/2 at sm
  change ((d:ℝ)+1)*rankTail K<ε/2 at rank
  apply lt_of_le_of_lt up
  calc
    _ = ((d:ℝ)+1)*rankTail K+(((d:ℝ)+1)*(distributionError x/x.primeCounting)+
      noiseConstant d*((((x:ℝ)+1)/(mesh x:ℝ))/x.primeCounting)) := by field_simp [pp.ne'];ring
    _ < _ := by linarith

#print axioms uniform_tail_of_bv
end
end Arxiv.«2211.10788».ShiftedPrimeTails
