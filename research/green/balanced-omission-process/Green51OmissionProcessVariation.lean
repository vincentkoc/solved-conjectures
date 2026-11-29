import Green51OverlapLevels
import Green51ConfigurationOverlap
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # Total variation for the entire set of labelled omissions -/

open scoped Pointwise

open Finset Filter Real
open scoped Topology Classical
namespace Green51BalancedOmissions

noncomputable def configuration_variation {X ι : Type*} [Fintype X] (U : Finset ι)
    (D : X → Finset ι) (p : ℝ) : ℝ :=
  (∑ S∈U.powerset,|configuration_mass D S-mark_mass U.card S.card p|)/2

theorem poisson_level_total (lam : ℝ) :
    Tendsto (fun k : ℕ => ∑ b∈range k,lam^b*exp (-lam)/b.factorial) atTop (𝓝 1) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp lam).tendsto_sum_nat
  rw [←Real.exp_eq_exp_ℝ] at h
  have lim := h.mul_const (exp (-lam))
  rw [←exp_add,add_neg_cancel,exp_zero] at lim
  apply lim.congr
  intro k
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem independent_marks_variation {X ι : ℕ → Type*} [∀ n,Fintype (X n)]
    [∀ n,Nonempty (X n)] [∀ n,DecidableEq (ι n)]
    (U : ∀ n,Finset (ι n)) (D : ∀ n,X n → Finset (ι n)) {lam : ℝ} (hl : 0 ≤ lam)
    (grow : Tendsto (fun n => (U n).card) atTop atTop) (sub : ∀ n x,D n x⊆U n)
    (inc : uniform_inclusions U D lam) :
    Tendsto (fun n => configuration_variation (U n) (D n) (lam/(U n).card)) atTop (𝓝 0) := by
  let p := fun n => lam/((U n).card:ℝ)
  let common := fun n S => min (configuration_mass (D n) S) (mark_mass (U n).card S.card (p n))
  let ov := fun n => ∑ S∈(U n).powerset,common n S
  have upto (k : ℕ) : Tendsto (fun n => ∑ b∈range k,∑ S∈(U n).powersetCard b,common n S) atTop
      (𝓝 (∑ b∈range k,lam^b*exp (-lam)/b.factorial)) :=
    tendsto_finsetSum _ fun b _ => overlap_level_limit U D grow sub inc b
  have small : Tendsto p atTop (𝓝 0) := (tendsto_const_nhds (x:=lam)).div_atTop (tendsto_natCast_atTop_atTop.comp grow)
  have hp : ∀ᶠ n in atTop,0 ≤ p n ∧ p n ≤ 1 :=
    (small.eventually_lt_const (by norm_num : (0:ℝ)<1)).mono fun n hn => ⟨div_nonneg hl (by positivity),hn.le⟩
  have lim : Tendsto ov atTop (𝓝 1) := by
    apply tendsto_order.mpr
    constructor
    · intro x hx
      obtain ⟨k,hk⟩ := ((poisson_level_total lam).eventually_const_lt hx).exists
      filter_upwards [(upto k).eventually_const_lt hk,hp] with n hn pn
      apply hn.trans_le
      apply level_overlap_le (U n) (common n) _ k
      intro S _
      exact le_min (configuration_nonneg ..) (mul_nonneg (pow_nonneg pn.1 _) (pow_nonneg (sub_nonneg.mpr pn.2) _))
    · intro x hx
      apply Eventually.of_forall
      intro n
      apply lt_of_le_of_lt _ hx
      rw [←configuration_total (U n) (D n) (sub n)]
      exact sum_le_sum fun S _ => min_le_left _ _
  have z := (tendsto_const_nhds (x:=(1:ℝ))).sub lim
  rw [sub_self] at z
  apply z.congr
  intro n
  exact (finite_overlap_deficit _ _ _ (configuration_total (U n) (D n) (sub n)) (mark_total (U n) (p n))).symm

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.configuration_variation
#print axioms Green51BalancedOmissions.poisson_level_total
#print axioms Green51BalancedOmissions.independent_marks_variation
