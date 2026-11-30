import CunninghamJonesLogarithmicBudget
import Mathlib.Data.Nat.Sqrt

/-! A monotone sublinear exponent dominating an arbitrary subpower enlargement at dyadic heights. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real Filter
open scoped Classical Topology
noncomputable section

def dyadicMaximum (e : ℕ→ℕ) (n : ℕ) := (range (2^(n+1))).sup e

def degreeEnvelope (e : ℕ→ℕ) (n : ℕ) := 12+n.sqrt+dyadicMaximum e n

theorem envelope_monotone (e : ℕ→ℕ) : Monotone (degreeEnvelope e) := by
  intro a b h
  have inc : range (2^(a+1))⊆range (2^(b+1)) :=
    range_mono (Nat.pow_le_pow_right (by decide) (by omega))
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.sqrt_le_sqrt h) _) (sup_mono inc)

theorem envelope_grows (e : ℕ→ℕ) : Tendsto (degreeEnvelope e) atTop atTop := by
  apply tendsto_atTop.mpr
  intro c
  filter_upwards [eventually_ge_atTop (c^2)] with n large
  have h := Nat.le_sqrt'.mpr large
  dsimp [degreeEnvelope]
  omega

theorem dyadic_maximum_sublinear (e : ℕ→ℕ)
    (small : Tendsto (fun L : ℕ => (e L:ℝ)/(Nat.log 2 L:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (dyadicMaximum e n:ℝ)/n) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro eps ep
  obtain ⟨N,ok⟩ := eventually_atTop.mp ((small.eventually_lt_const ep).and
    (log_two_tendsto.eventually_ge_atTop 1))
  let C := (range N).sup e
  have front := (tendsto_const_div_atTop_nhds_zero_nat (C:ℝ)).eventually_lt_const ep
  filter_upwards [front,eventually_ge_atTop (1:ℕ)] with n pay np
  have pos : 0<(n:ℝ) := by exact_mod_cast np
  have nonempty : (range (2^(n+1))).Nonempty := ⟨0,mem_range.mpr (Nat.two_pow_pos _)⟩
  obtain ⟨z,hz,eq⟩ := exists_mem_eq_sup _ nonempty e
  change dyadicMaximum e n=e z at eq
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),eq]
  by_cases high : N≤z
  · obtain ⟨small,pl⟩ := ok z high
    have zp : 0<(Nat.log 2 z:ℝ) := by exact_mod_cast pl
    have zn : Nat.log 2 z≤n := by
      have bound := mem_range.mp hz
      by_cases zz : z=0
      · simp [zz]
      exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) zz).mpr bound)
    have ze := (div_lt_iff₀ zp).mp small
    exact (div_lt_iff₀ pos).mpr (ze.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast zn) ep.le))
  · have le : e z≤C := le_sup (mem_range.mpr (by omega : z<N))
    exact (div_le_div_of_nonneg_right (by exact_mod_cast le) pos.le).trans_lt pay

theorem envelope_sublinear (e : ℕ→ℕ)
    (small : Tendsto (fun L : ℕ => (e L:ℝ)/(Nat.log 2 L:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (degreeEnvelope e n:ℝ)/n) atTop (𝓝 0) := by
  have root : Tendsto Nat.sqrt atTop atTop := by
    apply tendsto_atTop.mpr
    intro c
    exact (eventually_ge_atTop (c^2)).mono (fun n h => Nat.le_sqrt'.mpr h)
  have inv := (tendsto_natCast_atTop_atTop.comp root).const_div_atTop (1:ℝ)
  have sq : Tendsto (fun n : ℕ => (n.sqrt:ℝ)/n) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ inv
    filter_upwards [root.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n sp np
    change (n.sqrt:ℝ)/n≤1/(n.sqrt:ℝ)
    rw [div_le_div_iff₀ (by exact_mod_cast np : 0<(n:ℝ)) (by exact_mod_cast sp : 0<(n.sqrt:ℝ))]
    simpa using (by exact_mod_cast Nat.sqrt_le n : (n.sqrt:ℝ)*n.sqrt≤n)
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (12:ℝ)).add sq).add (dyadic_maximum_sublinear e small)
  simpa [degreeEnvelope,add_div] using lim

theorem envelope_covers (e : ℕ→ℕ) (L : ℕ) :
    4096*2^(e L)≤2^(degreeEnvelope e (Nat.log 2 L)) := by
  have inRange : L∈range (2^(Nat.log 2 L+1)) := mem_range.mpr (Nat.lt_pow_succ_log_self (by decide) L)
  have le : e L≤dyadicMaximum e (Nat.log 2 L) := le_sup inRange
  have pow := Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (by dsimp [degreeEnvelope];omega : 12+e L≤degreeEnvelope e (Nat.log 2 L))
  simpa [pow_add] using pow

#print axioms envelope_sublinear
#print axioms envelope_covers
end
end CunninghamChain.JonesFactorCounting
