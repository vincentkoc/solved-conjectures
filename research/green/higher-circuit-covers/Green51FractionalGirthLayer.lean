import Green51DensityRankTransfer

/-! # Choosing a Hamming layer for an arbitrary rational girth bound -/

open scoped Pointwise

open Finset Filter Real Green53ParityThreshold Green51NearThreshold Green51Hyperplane
open scoped Topology
namespace Green51HigherCircuitCovers

theorem rank_layer (a B m : ℕ) (hm : 0< m) {b : ℝ} (low : (a:ℝ)/m< b) :
    ∀ᶠ n : ℕ in atTop,∃ s : ℕ,a*n+B< m*(2*(s+1)+1) ∧ 2*(s:ℝ)+1≤ b*n := by
  have top : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop ((2*B+3)/(b-(a:ℝ)/m))] with n big
  let t := a*n/(2*m)
  let s := t+B+1
  have htm : a*n<2*m*(t+1) := Nat.lt_mul_div_succ _ (by omega)
  have positive : B≤ m*B := Nat.le_mul_of_pos_left B hm
  have rank : a*n+B< m*(2*(s+1)+1) := by dsimp only [s];nlinarith only [htm,positive,hm]
  refine ⟨s,rank,?_⟩
  have wNat : t*(2*m)≤ a*n := Nat.div_mul_le_self _ _
  have w : (t:ℝ)*(2*m)≤(a:ℝ)*n := by exact_mod_cast wNat
  have mr : (0:ℝ)< m := by exact_mod_cast hm
  have scaled : 2*(t:ℝ)≤(a:ℝ)/m*n := by
    rw [div_mul_eq_mul_div,le_div_iff₀ mr]
    linarith only [w]
  have margin := (div_le_iff₀ (sub_pos.mpr low)).mp big
  simp only [s,Nat.cast_add,Nat.cast_one]
  linarith only [scaled,margin]

theorem density_layer (a B m : ℕ) (ha : 0< a) (hm : 0< m) {c : ℝ} (hc : 0< c)
    (upper : 2*π*c^2<(m:ℝ)/a) :
    ∀ᶠ n : ℕ in atTop,∃ s : ℕ,a*n+B< m*(2*(s+1)+1) ∧ threshold (2*s)<1/2-c/√(n:ℝ) := by
  let b := 1/(2*π*c^2)
  have pos : 0<2*π*c^2 := by positivity
  have ar : (0:ℝ)< a := by exact_mod_cast ha
  have mr : (0:ℝ)< m := by exact_mod_cast hm
  have low : (a:ℝ)/m< b := by
    rw [div_lt_iff₀ mr,show b=1/(2*π*c^2) from rfl,div_mul_eq_mul_div,one_mul,lt_div_iff₀ pos]
    linarith only [(lt_div_iff₀ ar).mp upper]
  have root : √b=1/(√(2*π)*c) := by
    dsimp [b]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_mul (by positivity),Real.sqrt_sq hc.le]
  filter_upwards [rank_layer a B m hm low,eventually_ge_atTop (1:ℕ)] with n hs hn
  obtain ⟨s,rank,scale⟩ := hs
  refine ⟨s,rank,?_⟩
  have gp : 0<(2*s+1:ℕ) := by omega
  have gr : 0<((2*s+1:ℕ):ℝ) := by exact_mod_cast gp
  have size : ((2*s+1:ℕ):ℝ)≤ b*n := by simpa using scale
  have inv := div_le_div_of_nonneg_left (by positivity : 0≤1/√(2*π))
    (Real.sqrt_pos.mpr gr) (Real.sqrt_le_sqrt size)
  have bp : 0≤ b := by dsimp [b];positivity
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have sp : 0<√(2*π) := by positivity
  have eq : (1/√(2*π))/√(b*n)=c/√(n:ℝ) := by rw [Real.sqrt_mul bp,root];field_simp
  rw [eq] at inv
  have past := Green51CriticalWindow.past_odd_layer s (2*s+1) le_rfl
  simp only [threshold,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  linarith only [inv,past]

end Green51HigherCircuitCovers

#print axioms Green51HigherCircuitCovers.rank_layer
#print axioms Green51HigherCircuitCovers.density_layer
