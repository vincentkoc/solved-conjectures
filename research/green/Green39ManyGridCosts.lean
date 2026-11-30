import Green39ManyTestScales

/-! # The cost of simultaneous thinning at every level of the list -/

open Real Green39ManyTestScales

namespace Green39ManyGridCosts

theorem tests {N k h : ℕ} {t : ℝ} (hp : 0<h) (one : 1<t)
    (large : 4*(2:ℝ)^h ≤ t) (lim : (limit h:ℝ) ≤ t)
    (power : t^(degree h)=k) (order : (N:ℝ) ≤ t^(4*degree h)) :
    0<probes t ∧ probes t ≤ k ∧ limit h ≤ probes t ∧
    (((N^(h+2):ℕ):ℝ)*(probes t^(h-1)*(half t+half t)).choose (limit h)*
      (((probes t:ℕ):ℝ)/k)^(limit h)<1) := by
  have tp := zero_lt_one.trans one
  have kp : (0:ℝ)<k := power ▸ pow_pos tp _
  have s := Green39ThreeSetScales.rounded one.le 8
  have m := Green39ThreeSetScales.rounded one.le 3
  change t^8 ≤ (probes t:ℝ) ∧ (probes t:ℝ) ≤ 2*t^8 at s
  change t^3 ≤ (half t:ℝ) ∧ (half t:ℝ) ≤ 2*t^3 at m
  let M := half t+half t
  have mb : (M:ℝ)≤4*t^3 := by dsimp [M];push_cast;linarith only [m.2]
  have two : (2:ℝ)≤t := by linarith only [large,one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=h)]
  have grow : t≤t^8 := by simpa using pow_le_pow_right₀ one.le (by decide : 1≤8)
  have fit : (probes t:ℝ)≤k := by
    rw [←power]
    exact s.2.trans (Green39ThreeSetScales.absorb one.le two (by dsimp [degree];omega : 8<degree h))
  let m' := probes t^(h-1)*M
  have ratio : (m':ℝ)*((probes t:ℝ)/k) ≤ 1/t := by
    rw [←mul_div_assoc,div_le_div_iff₀ kp tp,one_mul,←power]
    have eq : (m':ℝ)*(probes t:ℝ)*t=(probes t:ℝ)^h*(M:ℝ)*t := by
      dsimp [m'];push_cast
      conv_rhs => rw [←Nat.sub_add_cancel (show 1≤h from hp),pow_succ]
      ring
    rw [eq]
    calc
      _ ≤ (2*t^8)^h*(4*t^3)*t := by gcongr;exact s.2
      _ = (4*(2:ℝ)^h)*t^(8*h+4) := by rw [mul_pow,←pow_mul,pow_add];ring
      _ ≤ _ := Green39ThreeSetScales.absorb one.le large (by dsimp [degree];omega)
  have ch : (m'.choose (limit h):ℝ) ≤ (m':ℝ)^(limit h) := by exact_mod_cast Nat.choose_le_pow ..
  refine ⟨by exact_mod_cast (pow_pos tp 8).trans_le s.1,by exact_mod_cast fit,by exact_mod_cast lim.trans (grow.trans s.1),?_⟩
  calc
    _ ≤ (t^(4*degree h))^(h+2)*((m':ℝ)*((probes t:ℝ)/k))^(limit h) := by
      rw [mul_pow,←mul_assoc,Nat.cast_pow]
      gcongr
    _ ≤ (t^(4*degree h))^(h+2)*(1/t)^(limit h) := by gcongr
    _ < 1 := by
      rw [div_pow,one_pow,←mul_div_assoc,mul_one,div_lt_one (by positivity),←pow_mul]
      exact pow_lt_pow_right₀ one (Nat.lt_succ_self _)

#print axioms tests

end Green39ManyGridCosts
