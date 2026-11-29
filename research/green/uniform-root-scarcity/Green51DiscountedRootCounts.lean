import Green51SubexponentialRootBudget
import Green51FixedSizeExceptionalBounds

/-! # Uniform exponential scarcity of second root orbits relative to one fixed missing direction -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51OneHoleRoots Green51SliceThreshold Filter Real
open scoped Topology

theorem discounted_count {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {m k : ℕ} (ord : Fintype.card V=8*m) (pos : 0< k) (valid : k≤4*m)
    {c : ℝ} (small : (overhead k:ℝ)*Real.exp (c*k)≤(2:ℝ)^(k-3*k/4)) :
    ((irregularRows V k).card:ℝ)*Real.exp (c*k)≤((4*m).choose k:ℝ)*2^k := by
  have finite : ((irregularRows V k).card:ℝ)≤(overhead k:ℝ)*(((4*m).choose k:ℝ)*2^(3*k/4)) :=
    by exact_mod_cast size_budget ord pos valid
  have p : 0≤((4*m).choose k:ℝ)*2^(3*k/4) := by positivity
  have d := mul_le_mul_of_nonneg_left small p
  have e := mul_le_mul_of_nonneg_right finite (Real.exp_pos (c*k)).le
  apply e.trans
  calc
    _ = (((4*m).choose k:ℝ)*2^(3*k/4))*((overhead k:ℝ)*Real.exp (c*k)) := by ring
    _ ≤ _ := d
    _ = _ := by rw [mul_assoc,←pow_add,show 3*k/4+(k-3*k/4)=k by omega]

theorem uniform_discount {c : ℝ} (hc : c< Real.log 2/4) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
      (m : ℕ), Fintype.card V=8*m → k≤4*m →
      ((irregularRows V k).card:ℝ)*Real.exp (c*k)≤((4*m).choose k:ℝ)*2^k := by
  filter_upwards [eventual_discount hc,eventually_ge_atTop 1] with k applyRate pos
  intro V _ _ _ _ m size valid
  exact discounted_count size pos valid applyRate

theorem incidence_discount {c : ℝ} (hc : c< Real.log 2/4) :
    ∀ᶠ k : ℕ in atTop, ∀ (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
      (m : ℕ), Fintype.card V=8*m → k≤4*m →
      ((irregularRows V k).card:ℝ)*Real.exp (c*k)*(8*m-1:ℕ)≤(incidence m k:ℝ) := by
  filter_upwards [uniform_discount hc] with k h
  intro V _ _ _ _ m size valid
  have e := mul_le_mul_of_nonneg_right (h V m size valid) (Nat.cast_nonneg (8*m-1) : (0:ℝ)≤_)
  simpa [incidence,Green51SliceThreshold.base,show 2*(2*m)=4*m by omega,mul_comm,mul_left_comm,mul_assoc] using e

end Green51RootScarcity

#print axioms Green51RootScarcity.discounted_count
#print axioms Green51RootScarcity.uniform_discount
#print axioms Green51RootScarcity.incidence_discount
