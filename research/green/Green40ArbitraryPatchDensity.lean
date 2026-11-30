import Green40ArbitraryCoverMinimum

/-! # A finite real-density inequality for the two-block repair -/

open Green40 Green40ArbitraryCoverMinimum Green40BallVolumeGrowth
open scoped ENNReal

namespace Green40ArbitraryPatchDensity

noncomputable def mass (R n : ℕ) : ℝ := (minimum R n : ℝ)/(2:ℝ)^n
noncomputable def density (R n : ℕ) := mass R n * (vol R n : ℝ)

theorem density_nonneg (R n : ℕ) : 0 ≤ density R n := by
  unfold density mass
  positivity

theorem original_density (R n : ℕ) : minDensityFinset n R = ENNReal.ofReal (density R n) := by
  rw [density_at_minimum, density, mass, div_mul_eq_mul_div, ENNReal.ofReal_div_of_pos (by positivity)]
  simp [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]

theorem volume_le_cube (R n : ℕ) : vol R n ≤ 2^n := by
  rw [← card_ball]
  simpa [ZMod.card] using (hammingBallFinset n R).card_le_univ

private theorem normalize {A B S T V : ℝ} {k : ℕ} (hs : 0<S) (ht : 0<T)
    (h : A*S^k ≤ k*T*S^k+B*S*(S-V)^k) :
    A/(S*T) ≤ k/S+B/T*(1-V/S)^k := by
  apply (div_le_iff₀ (mul_pos hs ht)).mpr
  calc
    A ≤ (k*T*S^k+B*S*(S-V)^k)/S^k := (le_div_iff₀ (pow_pos hs k)).mpr h
    _ = _ := by
      rw [show 1-V/S = (S-V)/S by field_simp, div_pow]
      field_simp

theorem mass_bound (R s t k : ℕ) :
    mass R (s+t) ≤ k/(2:ℝ)^s + mass R t*(1-(vol R s : ℝ)/(2:ℝ)^s)^k := by
  have h := (Nat.cast_le (α:=ℝ)).mpr (finite_recursion R s t k)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sub (volume_le_cube R s)] at h
  simpa only [mass,pow_add] using normalize (by positivity) (by positivity) h

private theorem trials {v x : ℝ} (hv : 0<v) (hv' : v≤1) (hx : 0≤x) :
    ∃ k : ℕ, (k:ℝ)*v ≤ x+v ∧ (1-v)^k ≤ Real.exp (-x) := by
  let k := ⌈x/v⌉₊
  have lo : x ≤ (k:ℝ)*v := (div_le_iff₀ hv).mp (Nat.le_ceil _)
  have hi : (k:ℝ) ≤ x/v+1 := (Nat.ceil_lt_add_one (div_nonneg hx hv.le)).le
  refine ⟨k,?_,?_⟩
  · calc
      (k:ℝ)*v ≤ (x/v+1)*v := mul_le_mul_of_nonneg_right hi hv.le
      _ = _ := by field_simp
  · calc
      (1-v)^k ≤ (Real.exp (-v))^k := pow_le_pow_left₀ (sub_nonneg.mpr hv') (Real.one_sub_le_exp_neg v) _
      _ = Real.exp ((k:ℝ)*(-v)) := (Real.exp_nat_mul ..).symm
      _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem density_recursion (R s t : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    density R (s+t) ≤ (x+(vol R s:ℝ)/2^s)*((vol R (s+t):ℝ)/vol R s) +
      (Real.exp (-x)*((vol R (s+t):ℝ)/vol R t))*density R t := by
  have pos (n : ℕ) : 0 < (vol R n : ℝ) := by exact_mod_cast vol_pos R n
  have hv : (vol R s : ℝ)/(2:ℝ)^s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast volume_le_cube R s)
  obtain ⟨k,cost,miss⟩ := trials (div_pos (pos s) (by positivity)) hv hx
  have cash : (k:ℝ)/(2:ℝ)^s ≤ (x+(vol R s:ℝ)/2^s)/vol R s := by
    apply (le_div_iff₀ (pos s)).mpr
    simpa only [div_mul_eq_mul_div,mul_div_assoc] using cost
  have mpos : 0 ≤ mass R t := by unfold mass; positivity
  calc
    density R (s+t) ≤ ((k:ℝ)/2^s + mass R t*(1-(vol R s:ℝ)/2^s)^k)*vol R (s+t) :=
      mul_le_mul_of_nonneg_right (mass_bound R s t k) (pos _).le
    _ ≤ ((x+(vol R s:ℝ)/2^s)/vol R s + mass R t*Real.exp (-x))*vol R (s+t) := by gcongr
    _ = _ := by
      unfold density
      field_simp [(pos t).ne',(pos s).ne']

#print axioms original_density
#print axioms mass_bound
#print axioms density_recursion

end Green40ArbitraryPatchDensity
