import Green72HallJacksonSudberyWild
import Green39ThetaSpacingInput

/-! Passing the prime-window construction to every sufficiently large square. -/
namespace Green72AsymptoticLowerBound
open Filter Green72 Green72HallJacksonSudberyWild Green39ThetaSpacingInput Green39PrimeLogApproximation
open scoped Topology

theorem prime_windows (pnt : MangoldtLimit) {b : ℝ} (bp : 0<b) (small : b<1/2) :
    ∀ᶠ N : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ Odd p ∧ b*(N:ℝ)<p ∧ 2*p≤N := by
  let scale := 1/(2*b)
  have eps : 1<scale := by
    dsimp [scale]
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have growing : Tendsto (fun N : ℕ => b*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop bp
  filter_upwards [growing.eventually (dense (theta_limit pnt) eps),growing.eventually_ge_atTop 2]
    with N ⟨p,prime,lo,hi⟩ big
  have p2 : 2<p := by exact_mod_cast big.trans_lt lo
  have eq : scale*(b*(N:ℝ))=(N:ℝ)/2 := by dsimp [scale];field_simp
  rw [eq] at hi
  refine ⟨p,prime,prime.odd_of_ne_two (by omega),lo,?_⟩
  exact_mod_cast (show (2:ℝ)*p≤N by linarith)

theorem every_large_grid (pnt : MangoldtLimit) {d : ℝ} (hd : d<3/2) :
    ∀ᶠ N : ℕ in atTop, d*(N:ℝ)≤AllowedSetSize 3 N := by
  let b := (max d 0+3/2)/6
  have dh : max d 0<3/2 := max_lt hd (by norm_num)
  have bp : 0<b := by dsimp [b];linarith [le_max_right d 0]
  have small : b<1/2 := by dsimp [b];linarith
  have margin : 0<3*b-d := by dsimp [b];linarith [le_max_left d 0]
  have room : Tendsto (fun N : ℕ => (3*b-d)*(N:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop margin
  filter_upwards [prime_windows pnt bp small,room.eventually_ge_atTop 3]
    with N ⟨p,pr,odd,lo,hi⟩ gap
  let _ : Fact p.Prime := ⟨pr⟩
  have lower : ((3*(p-1):ℕ):ℝ)≤(AllowedSetSize 3 N:ℝ) := by exact_mod_cast lower_bound hi odd
  rw [Nat.cast_mul,Nat.cast_sub pr.one_le] at lower
  push_cast at lower
  nlinarith only [lower,lo,gap]

#print axioms Green72AsymptoticLowerBound.prime_windows
#print axioms Green72AsymptoticLowerBound.every_large_grid
end Green72AsymptoticLowerBound
