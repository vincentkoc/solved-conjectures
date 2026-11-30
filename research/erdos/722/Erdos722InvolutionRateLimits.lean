import Erdos722InvolutionMixtureLaw

/-! A vanishing envelope independent of the labelled group, its prescribed
involution, and the chosen partial Steiner family. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology Equiv OddRegularPoisson RegularPacking RegularPoisson PoissonOverlap HigherRegularPacking
open scoped Classical
noncomputable section

def lawError (v r : ℕ) : ℝ := 8*(2*(1+meanError v r)*((switchBudget (2*r):ℝ)/v)+meanError v r)

theorem law_error_vanish {r : ℕ} (rank : 0<r) : Tendsto (fun v => lawError v r) atTop (𝓝 0) := by
  have e := mean_error_vanish rank
  have c := tendsto_const_div_atTop_nhds_zero_nat (𝕜:=ℝ) (switchBudget (2*r):ℝ)
  have all := (((tendsto_const_nhds (x:=(1:ℝ))).add e).const_mul 2).mul c
  simpa only [lawError,add_zero,mul_zero] using (all.add e).const_mul 8

theorem boundary_rate_bounds {r : ℕ} (rank : 2≤r) {w : ℝ} (wn : 0≤w) (wc : w≤1) :
    0≤boundaryMean r w ∧ boundaryMean r w≤3/4 := by
  have a : (4:ℝ)≤2^r := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 1≤2) rank)
  have b : (1:ℝ)≤(2*r).choose r := by exact_mod_cast (Nat.choose_pos (by omega : r≤2*r))
  have h : w^2≤1 := by nlinarith only [wc,mul_nonneg wn (sub_nonneg.mpr wc)]
  have first : w/(2:ℝ)^r≤1/4 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have second : w^2/(2*((2*r).choose r:ℝ))≤1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  exact ⟨by dsimp [boundaryMean];positivity,by dsimp [boundaryMean];linarith only [first,second]⟩

theorem uniform_boundary_law {G : Type*} [Group G] [Fintype G] [DecidableEq G] {r : ℕ} (rank : 2≤r)
    (D : Finset (Finset G)) (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (large : 8*(2*r)≤Fintype.card G) :
    (∑' j,|mixedAtom D s (2*r) j-poissonAtom (boundaryMean r (coverage D r (2*r))) j|)≤lawError (Fintype.card G) r := by
  let k := 2*r
  let v := Fintype.card G
  let μ := singleMean D s k+pairMean D s k
  let w := coverage D r k
  let rate := boundaryMean r w
  let e := meanError v r
  let c := (switchBudget k:ℝ)/v
  have wn : 0≤w := by dsimp [w,coverage];positivity
  have wc : w≤1 := by
    apply (div_le_one (by exact_mod_cast Nat.choose_pos (by dsimp [v,k];omega : r≤v))).mpr
    exact_mod_cast partial_block_count D uniform thin
  obtain ⟨nn,cap⟩ := boundary_rate_bounds rank wn wc
  have hi : rate≤3/4 := cap
  have small : rate<1 := by linarith only [hi]
  have close : |μ-rate|≤e := boundary_mean_bound D (by omega) uniform thin ord (by omega)
  have mc : μ≤1+e := by linarith only [le_abs_self (μ-rate),close,hi]
  have ec : 0≤e := (abs_nonneg _).trans close
  have cn : 0≤c := by dsimp [c];positivity
  have err := boundary_poisson_error (by omega : 0<r) D uniform thin ord large nn small
  refine err.trans ?_
  change 2*((2*μ*c+|μ-rate|)/(1-rate))≤8*(2*(1+e)*c+e)
  have top : 2*μ*c+|μ-rate|≤2*(1+e)*c+e :=
    add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mc (by norm_num)) cn) close
  have upper : 0≤2*(1+e)*c+e := by positivity
  have d : 1/4≤1-rate := by linarith only [hi]
  have mul := mul_le_mul_of_nonneg_left d upper
  have dd : 0<1-rate := sub_pos.mpr small
  field_simp
  nlinarith only [mul,top]

#print axioms lawError
#print axioms law_error_vanish
#print axioms boundary_rate_bounds
#print axioms uniform_boundary_law
end
end Erdos722.PrescribedInvolution
