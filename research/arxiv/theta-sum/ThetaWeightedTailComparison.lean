import ThetaLogTailWindow

/-! Transfer an asymptotic equivalent through tails with arbitrary nonnegative weights. -/
namespace Arxiv.«2501.03234».ThetaWeightedTailComparison
open Finset Real Filter Topology ThetaLogTailWindow
noncomputable section

theorem bound {u z : ℕ → ℝ} (hs : Summable u) (hz : Summable z) {K δ : ℝ} {Y : ℕ}
    (H : ∀ n≥Y,|z n-K*u n| ≤ δ*u n) :
    |total z Y-K*total u Y| ≤ δ*total u Y := by
  let g := fun n => cut z Y n-K*cut u Y n
  have hg : Summable g := (summable hz Y).sub ((summable hs Y).mul_left K)
  have eq : total z Y-K*total u Y=∑' n,g n := by simp [total,g,(summable hz Y).tsum_sub,tsum_mul_left,summable hs Y |>.mul_left K]
  rw [eq,total,←tsum_mul_left]
  calc _ ≤ ∑' n,‖g n‖ := norm_tsum_le_tsum_norm hg.norm
       _ ≤ _ := hg.norm.tsum_le_tsum (fun n => by
         by_cases h : Y≤n <;> simp [g,cut,h,Real.norm_eq_abs,H n] ) ((summable hs Y).mul_left δ)

theorem transfer {u z m : ℕ → ℝ} {K L : ℝ}
    (_hu : ∀ n,0 ≤ u n) (hs : Summable u) (hz : Summable z)
    (hm : ∀ᶠ Y in atTop,0 ≤ m Y)
    (near : ∀ δ : ℝ,0<δ → ∀ᶠ n : ℕ in atTop,|z n-K*u n| ≤ δ*u n)
    (H : Tendsto (fun Y => m Y*total u Y) atTop (𝓝 L)) :
    Tendsto (fun Y => m Y*total z Y) atTop (𝓝 (K*L)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let D := |L|+1
  have hD : 0<D := by dsimp [D];positivity
  let δ := ε/(2*D)
  have hd : 0<δ := by dsimp [δ];positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (near δ hd)
  have H' := (tendsto_const_nhds (x:=K)).mul H
  filter_upwards [eventually_ge_atTop N,hm,H.eventually_le_const (show L<D by dsimp [D];linarith only [le_abs_self L]),
    Metric.tendsto_nhds.mp H' (ε/2) (by positivity)] with y hy hm cap last
  have b := mul_le_mul_of_nonneg_left (bound hs hz (fun n hn => hN n (hy.trans hn))) hm
  have c := mul_le_mul_of_nonneg_left cap hd.le
  have e : |m y*total z y-K*(m y*total u y)|=m y*|total z y-K*total u y| := by
    rw [←abs_of_nonneg hm,←abs_mul];simp only [abs_of_nonneg hm];congr 1;ring
  have prod : δ*D=ε/2 := by dsimp [δ];field_simp
  rw [Real.dist_eq] at last ⊢
  have T := abs_add_le (m y*total z y-K*(m y*total u y)) (K*(m y*total u y)-K*L)
  rw [sub_add_sub_cancel,e] at T
  change |K*(m y*total u y)-K*L| < ε/2 at last
  rw [prod] at c
  linarith only [T,b,c,last]

#print axioms bound
#print axioms transfer
end
end Arxiv.«2501.03234».ThetaWeightedTailComparison
