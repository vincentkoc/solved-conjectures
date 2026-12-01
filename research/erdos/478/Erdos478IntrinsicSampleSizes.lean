import Erdos478FactorialMassMesh
import Erdos478SampleScaleLimits

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

noncomputable def intrinsicSize (p : ℕ) (t : ℝ) := ⌊t/mesh p⌋₊

theorem mesh_floor {p : ℕ} {t : ℝ} (hp : p.Prime) (mass : 0 < factorialMass p) (pt : 0 ≤ t) :
    t-mesh p ≤ mesh p*intrinsicSize p t ∧ mesh p*intrinsicSize p t ≤ t := by
  have pn : (0 : ℝ) < ((p-1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < p-1 by have := hp.two_le;omega)
  have pv : (0 : ℝ) < factorialMass p := by exact_mod_cast mass
  have pm : 0 < mesh p := div_pos (Real.sqrt_pos.mpr pv) pn
  have up := (le_div_iff₀ pm).mp (Nat.floor_le (div_nonneg pt pm.le))
  have low := (div_lt_iff₀ pm).mp (Nat.lt_floor_add_one (t/mesh p))
  unfold intrinsicSize
  constructor <;> nlinarith

theorem intrinsic_parameters (p : ℕ → ℕ) {t : ℝ} (pt : 0 < t)
    (prime : ∀ᶠ n in atTop, (p n).Prime) (grow : Tendsto p atTop atTop)
    (many : Tendsto (fun n => factorialMass (p n)) atTop atTop) :
    let H := fun n => intrinsicSize (p n) t
    let N := fun n => p n - 1
    Tendsto H atTop atTop ∧ Tendsto (fraction N H) atTop (𝓝 0) ∧ (∀ᶠ n in atTop, H n ≤ N n) ∧
      Tendsto (fun n => Real.sqrt (factorialMass (p n))*fraction N H n) atTop (𝓝 t) := by
  let H (n : ℕ) := intrinsicSize (p n) t
  let N (n : ℕ) := p n - 1
  let r (n : ℕ) := Real.sqrt (factorialMass (p n))
  have hz := factorial_mesh_zero p grow prime
  have root : Tendsto r atTop atTop := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp many)
  have pos : ∀ᶠ n in atTop, 0 < mesh (p n) := by
    filter_upwards [prime,many.eventually_gt_atTop 0] with n hp hv
    have hN : 0 < p n-1 := by have := hp.two_le;omega
    unfold mesh
    positivity
  have rate : Tendsto (fun n => t/mesh (p n)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro B
    let C := max 1 B
    have pc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
    filter_upwards [pos,hz.eventually_lt_const (div_pos pt pc)] with n h₁ h₂
    exact (le_max_right _ _).trans ((le_div_iff₀ h₁).2 (by nlinarith [(lt_div_iff₀ pc).1 h₂]))
  have sandwich : ∀ᶠ n in atTop, t-mesh (p n) ≤ r n*fraction N H n ∧ r n*fraction N H n ≤ t := by
    filter_upwards [prime,many.eventually_gt_atTop 0] with n hp hv
    simpa only [r,mesh,fraction,N,H,div_mul_eq_mul_div,mul_div_assoc] using mesh_floor hp hv pt.le
  have scaled : Tendsto (fun n => r n*fraction N H n) atTop (𝓝 t) := by
    have bottom := (tendsto_const_nhds (x := t)).sub hz
    rw [sub_zero] at bottom
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' bottom tendsto_const_nhds
      (sandwich.mono fun _ h => h.1) (sandwich.mono fun _ h => h.2)
  have sparse : Tendsto (fraction N H) atTop (𝓝 0) := by
    apply (scaled.div_atTop root).congr'
    filter_upwards [root.eventually_gt_atTop 0] with n hn
    change r n * fraction N H n / r n = _
    field_simp
  have fits : ∀ᶠ n in atTop, H n ≤ N n := by
    filter_upwards [sparse.eventually_lt_const zero_lt_one,prime] with n sm hp
    have hp' : 0 < N n := by dsimp [N];have := hp.two_le;omega
    have pn : (0 : ℝ) < N n := by exact_mod_cast hp'
    have h := (div_lt_one pn).mp sm
    exact_mod_cast h.le
  exact ⟨tendsto_nat_floor_atTop.comp rate,sparse,fits,scaled⟩

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.intrinsic_parameters
