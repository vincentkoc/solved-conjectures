import FisherPhysicalPadding

/-! A single strict witness to failure of ordinary convexity propagates to every
larger dimension, with an explicit sufficient variance for the added coordinates. -/

open Set Real

namespace Arxiv.«2605.18081».GaussianPadding

theorem original_witness {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f)
    {a b x y v : ℝ} (ha : 0≤a) (hb : 0≤b) (hab : a+b=1) (hx : 0 < x) (hy : 0 < y)
    (hv : 0 < v) (k : ℕ) (hg : 0 < gap (score f) a b x y)
    (margin : (k:ℝ)*a*b*(x-y)^2 < gap (score f) a b x y * v^3) :
    IsWeaklyAdmissible (pad f v k) ∧
      0 < gap (score (pad f v k)) a b x y ∧
      ¬ ConvexOn ℝ (Ioi 0) (fun t => fisherInformation (heatFlow (pad f v k) t)) := by
  let z := a*x+b*y
  have zp : 0 < z := by
    by_cases h : a=0
    · have e : b=1 := by linarith
      simp [z,h,e,hy]
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm h)) hx) (mul_nonneg hb hy.le)
  have pos : 0 < score f z := by
    unfold gap at hg
    change 0 < score f z-a*score f x-b*score f y at hg
    linarith [mul_nonneg ha (score_nonneg wf hx),mul_nonneg hb (score_nonneg wf hy)]
  have center := (score_pad wf hv zp k).2 pos
  have ux := (score_pad wf hv hx k).1
  have uy := (score_pad wf hv hy k).1
  have compare : gap (padded (score f) k v) a b x y ≤ gap (score (pad f v k)) a b x y := by
    unfold gap padded
    change _ ≤ score (pad f v k) z-a*score (pad f v k) x-b*score (pad f v k) y
    rw [center]
    dsimp [z]
    linarith only [mul_le_mul_of_nonneg_left ux ha,mul_le_mul_of_nonneg_left uy hb]
  have den : 0 < (v+x)*(v+y)*(v+a*x+b*y) := by positivity
  have v3 : v^3 ≤ (v+x)*(v+y)*(v+a*x+b*y) := by
    rw [pow_succ,pow_two]
    gcongr <;> linarith [mul_nonneg ha hx.le,mul_nonneg hb hy.le]
  have loss := (div_lt_iff₀ den).mpr (margin.trans_le (mul_le_mul_of_nonneg_left v3 hg.le))
  rw [gap_padded (score f) ha hb hab hx hy hv] at compare
  have newgap : 0 < gap (score (pad f v k)) a b x y := lt_of_lt_of_le (sub_pos.mpr loss) compare
  refine ⟨weak_pad wf hv k,newgap,?_⟩
  intro hc
  have H := hc.2 hx hy ha hb hab
  change score (pad f v k) (a*x+b*y) ≤ a*score (pad f v k) x+b*score (pad f v k) y at H
  unfold gap at newgap
  linarith

private theorem witness_of_failure {d : ℕ} {f : E d → ℝ}
    (bad : ¬ ConvexOn ℝ (Ioi 0) (score f)) :
    ∃ x y a b : ℝ, 0 < x ∧ 0 < y ∧ 0 ≤ a ∧ 0 ≤ b ∧ a+b=1 ∧ 0 < gap (score f) a b x y := by
  by_contra! no
  apply bad
  refine ⟨convex_Ioi _, fun x hx y hy a b ha hb hab => ?_⟩
  have h := no x y a b hx hy ha hb hab
  unfold gap at h
  change score f (a*x+b*y) ≤ a*score f x+b*score f y
  linarith

theorem all_larger_dimensions {d : ℕ} {f : E d → ℝ} (wf : IsWeaklyAdmissible f)
    (bad : ¬ ConvexOn ℝ (Ioi 0) (fun t => fisherInformation (heatFlow f t))) (k : ℕ) :
    ∃ g : E (d+k) → ℝ, IsWeaklyAdmissible g ∧
      ¬ ConvexOn ℝ (Ioi 0) (fun t => fisherInformation (heatFlow g t)) := by
  obtain ⟨x,y,a,b,hx,hy,ha,hb,hab,hg⟩ := witness_of_failure bad
  let N := (k:ℝ)*a*b*(x-y)^2
  let v := 1+N/gap (score f) a b x y
  have N0 : 0≤N := by dsimp [N]; positivity
  have hv : 1 ≤ v := by dsimp [v]; linarith [div_nonneg N0 hg.le]
  have lt : N < gap (score f) a b x y*v := by
    dsimp [v]; field_simp; nlinarith
  have v3 : v ≤ v^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg v),sq_nonneg (v-1)]
  obtain ⟨w,_,b⟩ := original_witness wf ha hb hab hx hy (by linarith : 0 < v) k hg
    (lt.trans_le (mul_le_mul_of_nonneg_left v3 hg.le))
  exact ⟨_,w,b⟩

theorem source_eventual_iff : (type_of% @Arxiv.«2605.18081».fisherInformationConvexity.variants.smooth) ↔
    ∃ D : ℕ, ∀ n ≥ D, ∃ f : E n → ℝ, IsWeaklyAdmissible f ∧
      ¬ ConvexOn ℝ (Ioi 0) (fun t => fisherInformation (heatFlow f t)) := by
  change (¬ ∀ d (f : E d → ℝ), IsWeaklyAdmissible f →
    ConvexOn ℝ (Ioi 0) (fun t => fisherInformation (heatFlow f t))) ↔ _
  constructor
  · intro H
    push Not at H
    obtain ⟨d,f,w,b⟩ := H
    refine ⟨d,fun n hn => ?_⟩
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
    exact all_larger_dimensions w b k
  · rintro ⟨d,H⟩ all
    obtain ⟨f,w,b⟩ := H d le_rfl
    exact b (all d f w)

#print axioms Arxiv.«2605.18081».GaussianPadding.original_witness
#print axioms Arxiv.«2605.18081».GaussianPadding.all_larger_dimensions
#print axioms Arxiv.«2605.18081».GaussianPadding.source_eventual_iff

end Arxiv.«2605.18081».GaussianPadding
