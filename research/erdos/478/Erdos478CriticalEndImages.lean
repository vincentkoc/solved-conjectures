import Erdos478LogarithmicEndDepth

/-! # Density one at the square-root and cube-root logarithmic boundaries -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def criticalCap (j : ℕ) (s a : ℝ) := capacity (j+2) (1+s+a)
def criticalWeight (j : ℕ) (s a : ℝ) (p : ℕ) : ℝ :=
  (criticalCap j s a p:ℝ)^j*(logDepth (criticalCap j s a p))^s

theorem critical_density (j : ℕ) {s a : ℝ} (hs : 0≤s) (ha : 0<a) :
    Tendsto (fun X : ℕ =>
      ((exceptions (criticalCap j s a) (criticalWeight j s a) X).card:ℝ)/X.primeCounting)
      atTop (𝓝 0) := by
  let N := criticalCap j s a
  have mono : Monotone N := capacity_mono _ _
  have growth : Tendsto N atTop atTop := capacity_top _ _
  have wn (p : ℕ) : 0≤criticalWeight j s a p :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (rpow_nonneg (logDepth_pos _).le _)
  have wmono : Monotone (criticalWeight j s a) := by
    intro p q pq
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (mono pq)) _)
      (rpow_le_rpow (logDepth_pos _).le (logDepth_mono (mono pq)) hs)
      (rpow_nonneg (logDepth_pos _).le _) (pow_nonneg (Nat.cast_nonneg _) _)
  have pos : ∀ᶠ X : ℕ in atTop, 0<N X := growth.eventually_ge_atTop 1
  apply exception_density mono wmono wn pos
  have lp := (tendsto_rpow_atTop ha).comp (logDepth_top.comp growth)
  have lim : Tendsto (fun X : ℕ => 8/(logDepth (N X))^a) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop lp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [pos] with X hn
    have nr : (1:ℝ)≤N X := by exact_mod_cast hn
    have nz : 0≤log (2*(N X:ℝ)) := log_nonneg (by linarith)
    change 0≤(criticalWeight j s a X)*(8*(N X:ℝ)^2*log (2*(N X:ℝ)))/X
    exact div_nonneg (mul_nonneg (wn X) (mul_nonneg (by positivity) nz)) (Nat.cast_nonneg _)
  · filter_upwards [pos,eventually_ge_atTop 1] with X hn hx
    let n := N X
    let l := logDepth n
    have nl : (0:ℝ)<n := by exact_mod_cast hn
    have lpos : 0<l := logDepth_pos _
    have xp : (0:ℝ)<X := by exact_mod_cast hx
    have logle : log (2*(n:ℝ))≤l := log_le_log (by positivity) (show 2*(n:ℝ)≤2*((n:ℝ)+1) by linarith)
    have budget : (n:ℝ)^(j+2)*l^(1+s+a)≤X := capacity_bound hn
    have expand : l^(1+s+a)=l^s*l*l^a := by rw [rpow_add lpos,rpow_add lpos,rpow_one];ring
    rw [expand,pow_add] at budget
    have factor := mul_le_mul_of_nonneg_left logle
      (show 0≤(n:ℝ)^j*l^s*n^2*l^a from by positivity)
    change ((n:ℝ)^j*l^s)*(8*(n:ℝ)^2*log (2*(n:ℝ)))/X≤8/l^a
    apply (div_le_div_iff₀ xp (rpow_pos_of_pos lpos a)).mpr
    nlinarith only [budget,factor]

/-- On each good prime this multiplier bounds the excess at *every* depth
meeting the displayed logarithmic budget. -/
theorem critical_at_depth {j H p : ℕ} {s a : ℝ} (hs : 0≤s)
    (good : ¬Excess (criticalCap j s a) (criticalWeight j s a) p)
    (hh : 0<H) (valid : H+1<p) (allowed : (H:ℝ)^(j+2)*(logDepth H)^(1+s+a)≤p) :
    (H:ℝ)^j*(logDepth H)^s*(2*H-(endValues p H).card:ℕ)<H := by
  have le : H≤criticalCap j s a p := capacity_ge (by omega) allowed
  have small : criticalWeight j s a p*(2*H-(endValues p H).card:ℕ)<H :=
    lt_of_not_ge fun bad => good ⟨H,hh,valid,le,bad⟩
  apply lt_of_le_of_lt _ small
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr le) j)
    (rpow_le_rpow (logDepth_pos _).le (logDepth_mono le) hs)
    (rpow_nonneg (logDepth_pos _).le _) (pow_nonneg (Nat.cast_nonneg _) _)

theorem square_root_image {H p : ℕ} {a : ℝ} (ha : 0<a)
    (good : ¬Excess (criticalCap 0 a a) (criticalWeight 0 a a) p)
    (hh : 0<H) (valid : H+1<p) (allowed : (H:ℝ)^2*(logDepth H)^(1+a+a)≤p) :
    (logDepth H)^a*(2*H-(endValues p H).card:ℕ)<H := by
  simpa only [pow_zero,one_mul] using critical_at_depth ha.le good hh valid allowed

theorem cube_root_image {H p : ℕ} [Fact p.Prime] {a : ℝ}
    (good : ¬Excess (criticalCap 1 0 a) (criticalWeight 1 0 a) p)
    (hh : 0<H) (valid : H+1<p) (allowed : (H:ℝ)^3*(logDepth H)^(1+a)≤p) :
    (endValues p H).card=2*H := by
  have cond : (H:ℝ)^(1+2:ℕ)*(logDepth H)^(1+0+a)≤p := by simpa using allowed
  have small := critical_at_depth (le_refl (0:ℝ)) good hh valid cond
  simp only [pow_one,rpow_zero,mul_one] at small
  have upper : (endValues p H).card≤2*H := by
    rw [endValues_card hh valid,←marks_card]
    exact card_image_le
  apply le_antisymm upper
  by_contra! lt
  have one : (1:ℝ)≤((2*H-(endValues p H).card:ℕ):ℝ) := by
    exact_mod_cast (show 1≤2*H-(endValues p H).card by omega)
  have bound := mul_le_mul_of_nonneg_left one (Nat.cast_nonneg (α:=ℝ) H)
  linarith only [bound,small]

#print axioms square_root_image
#print axioms cube_root_image
#print axioms critical_density
#print axioms critical_at_depth
end
end Erdos478.EndWindows
