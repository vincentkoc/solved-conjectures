import Green51HereditaryRemovalWindow

/-! # Uniform first-order sumset loss for every sublinear deletion budget -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram Green51RootedSumsetInfluence
namespace Green51HereditaryEditRadius
open scoped Classical Pointwise

theorem moment_convergence (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam η : ℝ} (pos : 0<lam) (ep : 0<η)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam))
    (width : Tendsto (fun i => (H i:ℝ)/s i) atTop (𝓝 0)) :
    Tendsto (fun i => ((moment_failures (d i) (s i) (H i) η).card:ℝ)/((2^(d i)).choose (s i):ℝ)) atTop (𝓝 0) := by
  obtain ⟨K,par⟩ := critical_room d s gd pos mass
  have lower := mass.eventually_const_lt (by linarith : lam/2<lam)
  let C : ℝ := (moment_constant K:ℝ)/η^4
  have cpos : 0≤C := by dsimp [C];positivity
  have final := ((width.pow 2).mul_const C).mul_const (1/lam)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using final)
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [par,lower,(tendsto_atTop.mp gs) 10] with i p m ten
    have sp : 0<(s i:ℝ) := by exact_mod_cast (show 0< s i by omega)
    have rate := moment_tail (H i) ep p.2.2.1 ten p.2.2.2.1
    have np : 0<(2:ℝ)^(d i) := by positivity
    have cap : (2:ℝ)^(d i)/(s i:ℝ)^2≤1/lam := by
      rw [div_le_div_iff₀ (by positivity) pos]
      rw [lt_div_iff₀ (by positivity)] at m
      linarith
    refine rate.trans ?_
    calc
      _ = ((H i:ℝ)/s i)^2*C*((2:ℝ)^(d i)/(s i:ℝ)^2) := by dsimp [C];field_simp <;> ring
      _ ≤ ((H i:ℝ)/s i)^2*C*(1/lam) := mul_le_mul_of_nonneg_left cap (by positivity)
      _ = _ := by simp

theorem sublinear (d s H : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    {lam : ℝ} (pos : 0<lam)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam))
    (width : Tendsto (fun i => (H i:ℝ)/s i) atTop (𝓝 0)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((deletion_failures (d i) (s i) (H i) lam ε).card:ℝ)/((2^(d i)).choose (s i):ℝ))
      atTop (𝓝 0) := by
  obtain ⟨K,par⟩ := critical_room d s gd pos mass
  have room : ∀ᶠ i in atTop,s i≤2^(d i) := par.mono fun _ h => h.2.2.1
  have e : 0<ε/4 := by positivity
  have dim : Tendsto (fun i => 3/(d i:ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp gd)
  have density := sumset_density d s gd gs room pos.le mass e
  have m := moment_convergence d s H gd gs pos e mass width
  have tail := reciprocal_decay d gd (2*(2*K:ℝ)^(2*K)+2)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (by simpa using (tail.add m).add density)
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [par,dim.eventually_lt_const e,width.eventually_lt_const e,(tendsto_atTop.mp gs) 1] with i p nn hh sp
    have hr : (H i:ℝ)≤ε/4*s i := (div_lt_iff₀ (by exact_mod_cast sp : 0<(s i:ℝ))).mp hh |>.le
    have inc := deletion_exception (s:=s i) (lam:=lam) ep nn.le hr
    have h := card_le_card inc
    have u := card_union_le (reliable_failures (d i) (s i) ∪ moment_failures (d i) (s i) (H i) (ε/4)) (sumset_failures (d i) (s i) lam (ε/4))
    have v := card_union_le (reliable_failures (d i) (s i)) (moment_failures (d i) (s i) (H i) (ε/4))
    have c := h.trans (u.trans (Nat.add_le_add_right v _))
    have b := finite_confidence p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
    calc _ ≤ (((reliable_failures (d i) (s i)).card:ℝ)+(moment_failures (d i) (s i) (H i) (ε/4)).card+
          (sumset_failures (d i) (s i) lam (ε/4)).card)/((2^(d i)).choose (s i):ℝ) := by
            apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast c
         _ ≤ _ := by rw [add_div,add_div];exact add_le_add (add_le_add b (le_refl _)) (le_refl _)

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.moment_convergence
#print axioms Green51HereditaryEditRadius.sublinear
