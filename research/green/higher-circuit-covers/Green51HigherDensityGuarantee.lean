import Green51HigherKernelDimension
import Green51FractionalGirthLayer
import Green51PairCoverDefect

/-! # Explicit codimension bounds at densities a square-root distance from one half -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51Hyperplane
open scoped Topology
namespace Green51HigherCircuitCovers

theorem fixed_coefficient (k : ℕ) (hk : 2≤ k) {c : ℝ} (hc : 0< c)
    (upper : 2*π*c^2<(2*(k:ℝ)+1)/(k+1)) :
    ∀ᶠ n : ℕ in atTop,n-k≤ Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ)) := by
  have u : 2*π*c^2<((2*k+1:ℕ):ℝ)/((k+1:ℕ):ℝ) := by exact_mod_cast upper
  filter_upwards [density_layer (k+1) (overhead k) (2*k+1) (by omega) (by omega) hc u] with n hs
  obtain ⟨s,rank,density⟩ := hs
  exact guaranteed_above k s n hk rank (by have pos : 0≤ c/√(n:ℝ) := by positivity
                                           linarith) density

theorem three_coordinates {c : ℝ} (hc : 0< c) (upper : 2*π*c^2<7/4) :
    ∀ᶠ n : ℕ in atTop,n-3≤ Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ)) :=
  fixed_coefficient 3 (by decide) hc (by norm_num;exact upper)

theorem below_two {c : ℝ} (hc : 0< c) (upper : 2*π*c^2<2) :
    ∃ k : ℕ,2≤ k ∧ ∀ᶠ n : ℕ in atTop,n-k≤ Green51.guaranteedMaxCosetDim n (1/2-c/√(n:ℝ)) := by
  let y := 2*π*c^2
  have gap : 0<2-y := by dsimp [y];linarith
  obtain ⟨j,hj⟩ := exists_nat_gt (1/(2-y))
  let k := j+2
  have num := (div_lt_iff₀ gap).mp hj
  have widen : (j:ℝ)<(k:ℝ)+1 := by dsimp [k];push_cast;linarith
  refine ⟨k,by dsimp [k];omega,fixed_coefficient k (by dsimp [k];omega) hc ?_⟩
  apply (lt_div_iff₀ (by positivity)).mpr
  change y*((k:ℝ)+1)<2*(k:ℝ)+1
  nlinarith only [num,mul_lt_mul_of_pos_right widen gap]

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.fixed_coefficient
#print axioms Green51HigherCircuitCovers.three_coordinates
#print axioms Green51HigherCircuitCovers.below_two
