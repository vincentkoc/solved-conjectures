import Green51DiscountedRootCounts
import Green51ConditionalDirectionLaw

/-! # Turning the uniform bound into a conditional probability for the one-hole family -/

open scoped Pointwise

namespace Green51RootScarcity
open Green51OneHoleRoots Green51BoundaryPairs Green51SliceThreshold Green51HyperplaneAsymptotic Filter Real
open scoped Topology

theorem population_bound {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    {m k : ℕ} (pos : 0< m) (valid : k≤4*m) (freq : 1/2< uniqueFraction V m k) :
    ((4*m).choose k:ℝ)*2^k ≤ (uniqueRows V k).card := by
  let S : ℝ := ((4*m).choose k:ℝ)*2^k
  have sp : 0< S := by dsimp [S]; positivity [Nat.choose_pos valid]
  have f : (2:ℝ)≤(↑(8*m-1):ℝ) := by exact_mod_cast (show 2≤8*m-1 by omega)
  have eq : (incidence m k:ℝ)=(↑(8*m-1):ℝ)*S := by
    simp [incidence,base,S,show 2*(2*m)=4*m by omega]
  rw [uniqueFraction,eq] at freq
  have a := (lt_div_iff₀ (mul_pos (by linarith) sp)).mp freq
  change S≤_
  nlinarith only [a,mul_le_mul_of_nonneg_right f sp.le]

theorem conditional_discount (k : ℕ→ℕ) (grow : Tendsto k atTop atTop)
    (valid : ∀ᶠ n in atTop, k n≤4*scale n)
    (population : Tendsto (fun n => uniqueFraction (Half n) (scale n) (k n)) atTop (𝓝 1))
    {c : ℝ} (hc : c< Real.log 2/4) : ∀ᶠ n in atTop,
    ((irregularRows (Half n) (k n)).card:ℝ)/(uniqueRows (Half n) (k n)).card≤ Real.exp (-c*k n) := by
  have disc := grow.eventually (uniform_discount hc)
  filter_upwards [disc,valid,population.eventually_const_lt (by norm_num : (1:ℝ)/2<1)] with n h ok frac
  have p := population_bound (show 0< scale n by unfold scale; positivity) ok frac
  have s : (0:ℝ)<((4*scale n).choose (k n):ℝ)*2^(k n) := by positivity [Nat.choose_pos ok]
  have e := (h (Half n) (scale n) (half_size n) ok).trans p
  rw [div_le_iff₀ (s.trans_le p)]
  have pos := Real.exp_pos (c*k n)
  apply (le_of_mul_le_mul_right _ pos)
  rwa [mul_assoc,mul_comm (Real.exp _) _,mul_assoc,←Real.exp_add,show c*(k n)+ -c*(k n)=0 by ring,Real.exp_zero,mul_one]

end Green51RootScarcity

#print axioms Green51RootScarcity.population_bound
#print axioms Green51RootScarcity.conditional_discount
