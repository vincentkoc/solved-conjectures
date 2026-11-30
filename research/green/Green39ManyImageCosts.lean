import Green39ManyTestScales
import Green39SelectionPowerCosts

/-! # The final hitting list for many-coordinate images -/

open Real Green39ManyTestScales

namespace Green39ManyImageCosts

noncomputable def images (h P : ℕ) (t : ℝ) : ℕ := ⌊t^(8*h)/(2*P)⌋₊
noncomputable def lastLength (P : ℕ) (t z : ℝ) : ℕ := ⌈24*P*t^8*z^2⌉₊

theorem costs {k N h P : ℕ} {t z : ℝ} (hp : 0<h) (pp : 0<P)
    (one : 1≤t) (large : 4*(P:ℝ)≤t) (zz : 1≤z)
    (power : t^(degree h)=k) (np : 0<N) (logs : log (N:ℝ)≤4*z) :
    images h P t*P < probes t^h ∧
    (∀ m : ℕ,k≤ m → (m:ℝ)≤k*z → N*(m-images h P t)^(lastLength P t z)< m^(lastLength P t z)) ∧
    (lastLength P t z:ℝ) ≤ (24*P+1)*t^8*z^2 := by
  have tp := zero_lt_one.trans_le one
  have kp : (0:ℝ)<k := power ▸ pow_pos tp _
  have zp := zero_lt_one.trans_le zz
  have pc : (0:ℝ)<P := by exact_mod_cast pp
  have low := Nat.floor_le (show 0 ≤ t^(8*h)/(2*P) by positivity)
  have up := Nat.lt_floor_add_one (t^(8*h)/(2*P))
  have vl := Nat.le_ceil (24*P*t^8*z^2)
  have vu := Nat.ceil_lt_add_one (show 0 ≤ 24*P*t^8*z^2 by positivity)
  change (images h P t:ℝ) ≤ _ at low
  change _ < (images h P t:ℝ)+1 at up
  change _ ≤ (lastLength P t z:ℝ) at vl
  change (lastLength P t z:ℝ) < _ at vu
  have big : 4*(P:ℝ) ≤ t^(8*h) := large.trans (by simpa using pow_le_pow_right₀ one (by omega : 1≤8*h))
  have left := (le_div_iff₀ (by positivity : 0<2*(P:ℝ))).mp low
  have right := (div_lt_iff₀ (by positivity : 0<2*(P:ℝ))).mp up
  have lower : t^(8*h)/(4*(P:ℝ)) ≤ images h P t := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [right,big]
  have fit : (images h P t:ℝ)≤k := by
    rw [←power]
    apply low.trans
    apply le_trans _ (pow_le_pow_right₀ one (by dsimp [degree];omega : 8*h≤degree h))
    exact div_le_self (pow_nonneg tp.le _) (by
      have po : (1:ℝ)≤P := by exact_mod_cast pp
      linarith)
  have sl := (Green39ThreeSetScales.rounded one 8).1
  change t^8≤(probes t:ℝ) at sl
  refine ⟨?_,?_,?_⟩
  · have bound : (images h P t:ℝ)*P<t^(8*h) := by linarith only [left,pow_pos tp (8*h)]
    rw [pow_mul] at bound
    exact_mod_cast bound.trans_le (pow_le_pow_left₀ (by positivity) sl h)
  · intro m km cap
    apply Green39SelectionPowerCosts.second (by exact_mod_cast kp.trans_le (by exact_mod_cast km : (k:ℝ)≤ m))
      np ((by exact_mod_cast fit : images h P t≤k).trans km)
    have budget := mul_le_mul logs cap (show 0≤(m:ℝ) by positivity) (by positivity)
    have cover := mul_le_mul lower vl (by positivity) (show 0≤(images h P t:ℝ) by positivity)
    have eq : t^(8*h)/(4*(P:ℝ))*(24*P*t^8*z^2)=6*(k:ℝ)*z^2 := by
      rw [←power,degree,Nat.mul_add,Nat.mul_one,pow_add]
      field_simp
      ring
    rw [eq] at cover
    nlinarith only [budget,cover,mul_pos kp (sq_pos_of_pos zp)]
  · have base : 1≤t^8*z^2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one) (one_le_pow₀ zz)
    linarith only [vu,base]

#print axioms costs

end Green39ManyImageCosts
