import Green51OmissionMomentScales

/-! # Poisson scaling of the matching occupancy factorial moments -/

open scoped Pointwise

open Filter Topology Green51BalancedOmissions
namespace Green51SlicePoissonHistogram

theorem paired_scaling (M s : ℕ→ℕ) (gm : Tendsto M atTop atTop) (gs : Tendsto s atTop atTop)
    {lam : ℝ} (mass : Tendsto (fun k => (s k:ℝ)^2/(4*(M k:ℝ))) atTop (𝓝 lam)) (r : ℕ) :
    Tendsto (fun k => ((M k).choose r:ℝ)*((s k).choose (2*r):ℝ)/((2*M k).choose (2*r):ℝ))
      atTop (𝓝 (lam^r/(r.factorial:ℝ))) := by
  have gn : Tendsto (fun k => 2*M k) atTop atTop := tendsto_atTop_mono (fun k => by omega) gm
  let A (n j : ℕ) : ℝ := (n.choose j)/(n:ℝ)^j
  have α : Tendsto (fun k => A (M k) r) atTop (𝓝 (1/(r.factorial:ℝ))) := (choose_normalized r).comp gm
  have β : Tendsto (fun k => A (s k) (2*r)) atTop (𝓝 (1/((2*r).factorial:ℝ))) :=
    (choose_normalized (2*r)).comp gs
  have δ : Tendsto (fun k => A (2*M k) (2*r)) atTop (𝓝 (1/((2*r).factorial:ℝ))) :=
    (choose_normalized (2*r)).comp gn
  have ne : 1/((2*r).factorial:ℝ)≠0 := by positivity
  have lim := (α.mul (β.div δ ne)).mul (mass.pow r)
  rw [div_self ne,mul_one,one_div_mul_eq_div] at lim
  apply lim.congr'
  filter_upwards [(tendsto_atTop.mp gm) (r+1),(tendsto_atTop.mp gs) 1] with k hm hs
  have mp : (0:ℝ)<M k := by exact_mod_cast (show 0<M k by omega)
  have sp : (0:ℝ)< s k := by exact_mod_cast (show 0< s k by omega)
  have cp : (0:ℝ)<((2*M k).choose (2*r):ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2*r≤2*M k)
  dsimp [A]
  push_cast
  simp only [div_pow,mul_pow,pow_mul]
  field_simp [ne_of_gt mp,ne_of_gt sp,ne_of_gt cp]
  ring

end Green51SlicePoissonHistogram

#print axioms Green51SlicePoissonHistogram.paired_scaling
