import CunninghamJonesOrderScale
import CunninghamJonesTypicalOrderExceptions
import CunninghamJonesSmallPrimeParts
import Mathlib.Analysis.SpecificLimits.Normed

/-! The joint exceptional set has density zero along the chosen dyadic scales. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter Real
open scoped Classical Topology
noncomputable section

def heavyDegreeParts (X u : ℕ) :=
  (Ico 1 (X+1)).filter fun j => 2^(u^7)≤ smallPrimePart (2^(u^6)) j

def compositeDegreeExceptions (X : ℕ) :=
  let n := Nat.log 2 X
  let u := degreeOrderScale n
  range (2^(n/2)) ∪ (heavyDegreeParts X u ∪ orderExceptions X u)

theorem scaled_degree_exception_bound {X u n : ℕ} (xp : 0<X) (np : 0<n) (ne : n=Nat.log 2 X)
    (ue : u=degreeOrderScale n) : ((compositeDegreeExceptions X).card:ℝ)/X≤
    1/(2:ℝ)^(n/2)+4/u+(4*258^3:ℝ)*(u:ℝ)^24/2^u := by
  have up : 0<u := by rw [ue];exact order_scale_pos _
  have ux : 0<(u:ℝ) := by exact_mod_cast up
  have xx : 0<(X:ℝ) := by exact_mod_cast xp
  have rn := (order_scale_range np).2
  rw [←ue] at rn
  have sub : 2^(n/2)*2^(n/2)≤X := by
    rw [←pow_add]
    exact (Nat.pow_le_pow_right (by decide) (by omega : n/2+n/2≤n)).trans (ne ▸ Nat.pow_log_le_self 2 xp.ne')
  have front : ((2^(n/2):ℕ):ℝ)/X≤1/(2:ℝ)^(n/2) := by
    rw [div_le_div_iff₀ xx (by positivity)]
    simpa using (by exact_mod_cast sub : (2:ℝ)^(n/2)*2^(n/2)≤X)
  let S := heavyDegreeParts X u
  have mass : u^7*S.card≤4*X*u^6 :=
    large_small_part_count S (filter_subset _ _) (fun j hj => (mem_filter.mp hj).2)
  have weak : u*S.card≤4*X := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos up : 0<u^6)
    nlinarith only [mass]
  have small : (S.card:ℝ)/X≤4/u := by
    rw [div_le_div_iff₀ xx ux]
    simpa [mul_comm] using (by exact_mod_cast weak : (u:ℝ)*S.card≤4*X)
  have e := order_exception_count xp up
  rw [←ne] at e
  push_cast at e
  have high : (n:ℝ)+2≤258*(u:ℝ)^8 := by
    have nr : (n:ℝ)≤256*(u:ℝ)^8 := by exact_mod_cast rn.le
    have one : (1:ℝ)≤(u:ℝ)^8 := by exact_mod_cast (Nat.pow_pos up : 0<u^8)
    linarith
  have cub := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)+2) high 3
  have err : ((orderExceptions X u).card:ℝ)/X≤(4*258^3:ℝ)*(u:ℝ)^24/2^u := by
    rw [div_le_div_iff₀ xx (by positivity)]
    nlinarith only [e,mul_le_mul_of_nonneg_left cub (by positivity : 0≤4*(X:ℝ))]
  have count : (compositeDegreeExceptions X).card≤2^(n/2)+(S.card+(orderExceptions X u).card) := by
    dsimp only [compositeDegreeExceptions]
    rw [←ne,←ue]
    exact (card_union_le _ _).trans (by rw [card_range];exact Nat.add_le_add_left (card_union_le _ _) _)
  have bound := div_le_div_of_nonneg_right (Nat.cast_le.mpr count : ((compositeDegreeExceptions X).card:ℝ)≤_) xx.le
  push_cast at bound
  rw [add_div,add_div] at bound
  push_cast at front
  linarith only [bound,front,small,err]

theorem composite_degree_exception_density :
    Tendsto (fun X : ℕ => ((compositeDegreeExceptions X).card:ℝ)/X) atTop (𝓝 0) := by
  have h := log_two_tendsto
  have grow := order_scale_grows.comp h
  have half : Tendsto (fun n : ℕ => n/2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro a
    filter_upwards [eventually_ge_atTop (2*a)] with n large
    omega
  have a := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp (half.comp h)).const_div_atTop (1:ℝ)
  have b := (tendsto_natCast_atTop_atTop.comp grow).const_div_atTop (4:ℝ)
  have c := ((tendsto_pow_const_div_const_pow_of_one_lt 24 (by norm_num : (1:ℝ)<2)).comp grow).const_mul (4*258^3:ℝ)
  apply squeeze_zero' (Eventually.of_forall fun X => by positivity) _ (by simpa using (a.add b).add c)
  filter_upwards [eventually_ge_atTop (1:ℕ),h.eventually_ge_atTop 1] with X xp np
  simpa only [Function.comp_apply,mul_div_assoc,one_div] using scaled_degree_exception_bound xp np rfl rfl

#print axioms composite_degree_exception_density
end
end CunninghamChain.JonesFactorCounting
