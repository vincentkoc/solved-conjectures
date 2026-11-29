import Green51SecondaryOscillation

/-! # The exact logarithmic liminf and limsup of the half-density hyperplane guarantee -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51CircuitQuantization

theorem secondary_window : ∀ᶠ n : ℕ in atTop,
    1-1/(Nat.log 2 n:ℝ)≤ secondary n ∧ secondary n≤2+3/(Nat.log 2 n:ℝ) := by
  filter_upwards [eventually_ge_atTop 32] with n hn
  have p : 1≤Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) (by omega)).2 (by norm_num;omega)
  have pos : 0<(Nat.log 2 n:ℝ) := by exact_mod_cast (show 0<Nat.log 2 n by omega)
  obtain ⟨low,high⟩ := outer_window hn
  constructor
  · apply (le_div_iff₀ pos).mpr
    field_simp [pos.ne']
    linarith only [low]
  · apply (div_le_iff₀ pos).mpr
    field_simp [pos.ne']
    linarith only [high]

theorem extrema : liminf secondary atTop=1 ∧ limsup secondary atTop=2 := by
  let L (n : ℕ) := (Nat.log 2 n:ℝ)
  have log_inf : Tendsto (Nat.log 2) atTop atTop := by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (2^s),eventually_ge_atTop 1] with n h hn
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 h
  have inv : Tendsto (fun n => (1:ℝ)/L n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat.comp log_inf
  have low : Tendsto (fun n => 1-1/L n) atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub inv
  have high : Tendsto (fun n => 2+3/L n) atTop (𝓝 2) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:=(2:ℝ))).add (inv.const_mul 3)
  have bottom : atTop.IsBoundedUnder (·≥·) secondary := by
    refine ⟨0,?_⟩
    change ∀ᶠ n : ℕ in atTop, 0≤ secondary n
    filter_upwards [secondary_window,low.eventually_const_lt (by norm_num : (0:ℝ)<1)] with n s z
    exact z.le.trans s.1
  have top : atTop.IsBoundedUnder (·≤·) secondary := by
    refine ⟨3,?_⟩
    change ∀ᶠ n : ℕ in atTop, secondary n≤3
    filter_upwards [secondary_window,high.eventually_lt_const (by norm_num : (2:ℝ)<3)] with n s z
    exact s.2.trans z.le
  have lo := liminf_le_liminf (u:=fun n => 1-1/L n) (v:=secondary) (secondary_window.mono fun _ h => h.1)
    low.isBoundedUnder_ge top.isCoboundedUnder_flip
  have hi := limsup_le_limsup (u:=secondary) (v:=fun n => 2+3/L n) (secondary_window.mono fun _ h => h.2)
    bottom.isCoboundedUnder_flip high.isBoundedUnder_le
  rw [low.liminf_eq] at lo
  rw [high.limsup_eq] at hi
  let i (d : ℕ) := 2^d+d
  let j (d : ℕ) := 3*2^d
  have fi : Tendsto i atTop atTop := tendsto_atTop_mono (fun d => Nat.le_add_left d (2^d)) tendsto_id
  have fj : Tendsto j atTop atTop := tendsto_atTop_mono (fun d => by
    dsimp [j];have key := Nat.lt_two_pow_self (n:=d);omega) tendsto_id
  have l : Tendsto (secondary ∘ i) atTop (𝓝 1) := secondary_first
  have r : Tendsto (secondary ∘ j) atTop (𝓝 2) := secondary_second
  have ci : Tendsto secondary (map i atTop) (𝓝 1) := tendsto_map' l
  have cj : Tendsto secondary (map j atTop) (𝓝 2) := tendsto_map' r
  have a := fi.liminf_le_liminf_comp ci.isCoboundedUnder_ge bottom
  have b := fj.limsup_comp_le_limsup cj.isCoboundedUnder_le top
  rw [l.liminf_eq] at a
  rw [r.limsup_eq] at b
  exact ⟨le_antisymm a lo,le_antisymm hi b⟩

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.secondary_window
#print axioms Green51CircuitQuantization.extrema
