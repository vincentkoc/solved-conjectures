import Green51LogarithmicRowThreshold
import Green51ConditionalDirectionLaw
import Green51ManyQuarterSizeRoots

/-! # Sumsets with a prescribed root size and largest affine flat above the threshold -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51BoundaryPairs Green51HyperplaneAsymptotic Green51ProfileLaws Filter Finset Module
open scoped Topology
theorem supercritical_exceptions (k : ℕ → ℕ) {ε : ℝ} (pos : 0<ε)
    (sizes : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n ∧
      16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n) ≤ (k n:ℝ)^2) :
    Tendsto (fun n => fraction (Half n) (scale n) (k n)) atTop (𝓝 1) ∧
    Tendsto (fun n => ((uniqueRows (Half n) (k n)).card:ℝ)/(selected (Half n) {k n}).card)
      atTop (𝓝 1) := by
  have law := logarithmic_window k pos sizes
  exact ⟨law,conditional_limit k (sizes.mono fun _ hn => ⟨hn.1,hn.2.1⟩) law⟩

theorem many_sumsets_at_size (k : ℕ → ℕ) {ε : ℝ} (pos : 0<ε)
    (sizes : ∀ᶠ n in atTop, 0<k n ∧ k n≤4*scale n ∧
      16*(1+ε)*(scale n:ℝ)*Real.log (8*scale n) ≤ (k n:ℝ)^2)
    {η : ℝ} (below : η<1) : ∀ᶠ n in atTop,
    η*(incidence (scale n) (k n):ℝ) < (dimensionFamily (Half n) (k n) (n+1)).card := by
  have valid := sizes.mono fun _ hn => And.intro hn.1 hn.2.1
  have limit := unique_limit k valid (logarithmic_window k pos sizes)
  filter_upwards [valid,limit.eventually_const_lt below] with n hn near
  have ord := half_size n
  have nz := Fintype.card_pos (α:=Half n)
  have ip : 0 < incidence (scale n) (k n) :=
    Nat.mul_pos (by omega : 0<8*scale n-1) (base_pos (2*scale n) _ (by omega))
  have ipR : 0<(incidence (scale n) (k n):ℝ) := by exact_mod_cast ip
  have got := (lt_div_iff₀ ipR).mp near
  have dim : finrank (ZMod 2) (Half n)=(n+1)+2 := by simp [Half]
  have enough := unique_to_dimension (n+1) (k n) dim (by omega) hn.1
  exact got.trans_le (Nat.cast_le.mpr enough)

end Green51SliceThreshold

#print axioms Green51SliceThreshold.supercritical_exceptions
#print axioms Green51SliceThreshold.many_sumsets_at_size
