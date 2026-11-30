import Green51OmissionMomentScales

/-! # Poisson scaling for a rectangular incidence count -/

open scoped Pointwise

open Filter Topology Green51BalancedOmissions
namespace Green51CrossSumProfiles

theorem rectangular_scaling (N a b : ℕ→ℕ) (gn : Tendsto N atTop atTop)
    (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop) {lam : ℝ}
    (mass : Tendsto (fun k => (a k:ℝ)*b k/N k) atTop (𝓝 lam)) (r : ℕ) :
    Tendsto (fun k => ((a k).choose r:ℝ)*((b k).choose r:ℝ)/((N k).choose r:ℝ))
      atTop (𝓝 (lam^r/(r.factorial:ℝ))) := by
  let A (n : ℕ) : ℝ := (n.choose r)/(n:ℝ)^r
  have α : Tendsto (fun k => A (a k)) atTop (𝓝 (1/(r.factorial:ℝ))) := (choose_normalized r).comp ga
  have β : Tendsto (fun k => A (b k)) atTop (𝓝 (1/(r.factorial:ℝ))) := (choose_normalized r).comp gb
  have δ : Tendsto (fun k => A (N k)) atTop (𝓝 (1/(r.factorial:ℝ))) := (choose_normalized r).comp gn
  have ne : 1/(r.factorial:ℝ)≠0 := by positivity
  have lim := (α.mul (β.div δ ne)).mul (mass.pow r)
  rw [div_self ne,mul_one,one_div_mul_eq_div] at lim
  apply lim.congr'
  filter_upwards [(tendsto_atTop.mp gn) (r+1),(tendsto_atTop.mp ga) 1,(tendsto_atTop.mp gb) 1] with k hn ha hb
  have np : (0:ℝ)<N k := by exact_mod_cast (show 0<N k by omega)
  have ap : (0:ℝ)<a k := by exact_mod_cast (show 0<a k by omega)
  have bp : (0:ℝ)<b k := by exact_mod_cast (show 0<b k by omega)
  have cp : (0:ℝ)<((N k).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r≤N k)
  dsimp [A]
  simp only [div_pow,mul_pow]
  field_simp [ne_of_gt np,ne_of_gt ap,ne_of_gt bp,ne_of_gt cp]

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.rectangular_scaling
