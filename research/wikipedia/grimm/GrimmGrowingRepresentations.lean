import GrimmRankinScale

/-! Density-one simultaneous prime representations for a growing range of interval lengths. -/
namespace Grimm.SmoothIntervals
open Finset Real Filter
open scoped Topology

theorem growing_exception_bound {c b : ℝ} (hc : 0<c) (hb : 0<b) (hcb : c*(c+b)<1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ k : ℕ, 2 ≤ k → (k:ℝ) ≤ exp (c*scale (log X)) →
      ((failures X k).card:ℝ)/X ≤ 2*exp (-b*scale (log X)) := by
  let a := (c*(c+b)+1/2)/2
  have ac : c*(c+b)<a := by dsimp [a];linarith
  have ah : a<1/2 := by dsimp [a];linarith
  have c1 : c<1 := by
    by_contra! bad
    nlinarith [mul_nonneg (sub_nonneg.mpr bad) (add_nonneg hc.le hb.le),mul_pos hc hb]
  have lg : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lg.eventually (optimized_parameters hc c1 hb ac ah),eventually_ge_atTop 1]
    with X hy hx k hk hsize
  let H := scale (log X)
  let d := a*log (log X)/(c*H)
  obtain ⟨dp,dh,cH,all⟩ := hy
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have xp : 0<(X:ℝ) := by exact_mod_cast hx
  have hlog : log k ≤ c*H := (Real.log_le_iff_le_exp kp).mpr hsize
  have kle : k≤X := by exact_mod_cast ((Real.log_le_log_iff kp xp).mp (hlog.trans cH))
  have e := all (log k) (log_nonneg (by exact_mod_cast (show 1≤k by omega))) hlog
  exact (finite_exception_bound hk kle dp dh).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr e) (by norm_num))

noncomputable def lengthCut (c : ℝ) (X : ℕ) : ℕ := ⌊exp (c*scale (log X))⌋₊

theorem represented_mono {n k l : ℕ} (h : k ≤ l) (hl : represented n l) : represented n k := by
  obtain ⟨f,hf⟩ := hl
  exact ⟨(Fin.castLEEmb h).trans f,fun i => hf (Fin.castLEEmb h i)⟩

noncomputable def simultaneousFailures (X K : ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 X).filter fun n => ∃ k ≤ K, ¬ represented n k

theorem simultaneous_eq (X K : ℕ) : simultaneousFailures X K = failures X K := by
  classical
  ext n
  simp only [simultaneousFailures,failures,mem_filter]
  constructor
  · rintro ⟨hm,k,hk,fail⟩
    exact ⟨hm,fun rep => fail (represented_mono hk rep)⟩
  · rintro ⟨hm,fail⟩
    exact ⟨hm,K,le_rfl,fail⟩

theorem scale_atTop : Tendsto scale atTop atTop :=
  tendsto_sqrt_atTop.comp (tendsto_id.atTop_mul_atTop₀ tendsto_log_atTop)

theorem original_density_one {c : ℝ} (hc : 0<c) (hc' : c^2<1/2) :
    Tendsto (fun X : ℕ => ((simultaneousFailures X (lengthCut c X)).card:ℝ)/X) atTop (𝓝 0) := by
  let b := (1/2-c^2)/(2*c)
  have bp : 0<b := div_pos (sub_pos.mpr hc') (by positivity)
  have hcb : c*(c+b)<1/2 := by dsimp [b];field_simp; nlinarith
  have H : Tendsto (fun X : ℕ => scale (log X)) atTop atTop :=
    scale_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have large := (tendsto_exp_atTop.comp ((tendsto_const_mul_atTop_of_pos hc).mpr H)).eventually_ge_atTop 2
  have tiny : Tendsto (fun X : ℕ => 2*exp (-b*scale (log X))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr bp)).mpr H)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun X => by positivity) ?_ tiny
  filter_upwards [large,growing_exception_bound hc bp hcb] with X hX h
  rw [simultaneous_eq]
  exact h (lengthCut c X) ((Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using hX))
    (Nat.floor_le (exp_pos _).le)

theorem original_type :
    (type_of% Grimm.grimm_conjecture) ↔
      ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (∀ i : Fin k, (n+i).Composite) → represented n k := Iff.rfl

#print axioms Grimm.SmoothIntervals.growing_exception_bound
#print axioms Grimm.SmoothIntervals.simultaneous_eq
#print axioms Grimm.SmoothIntervals.original_density_one
#print axioms Grimm.SmoothIntervals.original_type
end Grimm.SmoothIntervals
