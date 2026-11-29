import Green51OneDirectionBounds
import Green51SupercriticalWindows

/-! # Conditional concentration on one missing sum direction -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51BoundaryPairs Green51HyperplaneAsymptotic Green51ProfileLaws Filter Finset
open scoped Topology
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def uniqueFraction (V : Type*) [AddCommGroup V] [Module (ZMod 2) V]
    [Fintype V] [DecidableEq V] (q k : ℕ) : ℝ := ((uniqueRows V k).card:ℝ)/incidence q k

theorem unique_sandwich (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) (bound : k≤4*q) :
    2*fraction V q k - 1 ≤ uniqueFraction V q k ∧ uniqueFraction V q k ≤ fraction V q k := by
  have vp := Fintype.card_pos (α:=V)
  have ip : 0 < incidence q k := Nat.mul_pos (by omega : 0<8*q-1) (base_pos (2*q) k (by omega))
  have ipR : 0<(incidence q k:ℝ) := by exact_mod_cast ip
  have h := single_direction_bounds q k order pos
  have h₀ : 2*((selected V {k}).card:ℝ) ≤ (incidence q k:ℝ)+(uniqueRows V k).card := by exact_mod_cast h.2
  unfold uniqueFraction fraction
  constructor
  · rw [le_div_iff₀ ipR,sub_mul,mul_assoc,div_mul_cancel₀ _ ipR.ne']
    linarith
  · exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h.1) ipR.le

theorem unique_limit (k : ℕ → ℕ)
    (valid : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n)
    (law : Tendsto (fun n => fraction (Half n) (scale n) (k n)) atTop (𝓝 1)) :
    Tendsto (fun n => uniqueFraction (Half n) (scale n) (k n)) atTop (𝓝 1) := by
  have lower : Tendsto (fun n => 2*fraction (Half n) (scale n) (k n)-1) atTop (𝓝 1) := by
    have := (law.const_mul 2).sub_const 1
    norm_num at this
    exact this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower law
  · filter_upwards [valid] with n hn
    exact (unique_sandwich _ _ (half_size n) hn.1 hn.2).1
  · filter_upwards [valid] with n hn
    exact (unique_sandwich _ _ (half_size n) hn.1 hn.2).2

theorem conditional_limit (k : ℕ → ℕ)
    (valid : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n)
    (law : Tendsto (fun n => fraction (Half n) (scale n) (k n)) atTop (𝓝 1)) :
    Tendsto (fun n => ((uniqueRows (Half n) (k n)).card:ℝ)/(selected (Half n) {k n}).card)
      atTop (𝓝 1) := by
  have h := (unique_limit k valid law).div law (by norm_num)
  simp only [div_one] at h
  apply h.congr'
  filter_upwards [valid] with n hn
  have sz := half_size n
  have nz := Fintype.card_pos (α:=Half n)
  have ip : 0 < incidence (scale n) (k n) :=
    Nat.mul_pos (by omega : 0<8*scale n-1) (base_pos (2*scale n) _ (by omega))
  exact div_div_div_cancel_right₀ (by exact_mod_cast ip.ne') _ _

end Green51SliceThreshold

#print axioms Green51SliceThreshold.uniqueFraction
#print axioms Green51SliceThreshold.unique_sandwich
#print axioms Green51SliceThreshold.unique_limit
#print axioms Green51SliceThreshold.conditional_limit
