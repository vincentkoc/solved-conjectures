import Green95OneCarryOutputs

/-! The optimal exponential growth rate, over all full carry masks for consecutive lengths. -/

open Green95OneCarryConstruction Green95PrescribedCarryOutputs Green95CarryPathGrowth
open Green95CarryPathSpectrum Green95OneCarryOutputs Filter Real
open scoped Topology

namespace Green95OptimalCarryRate

noncomputable def maximum (g n : ℕ) : ℕ := sSup (Set.range (fun c => (outputs g n c).ncard))

theorem fixed_le_max {g : ℕ} (hg : 1 < g) (n : ℕ) (c : ℕ → Bool) :
    (outputs g (n+1) c).ncard ≤ maximum g (n+1) := by
  apply le_csSup _ (Set.mem_range_self c)
  exact ⟨total g n, fun _ ⟨b, hb⟩ => hb ▸ fixed_bound hg n b⟩

theorem maximum_bound {g : ℕ} (hg : 1 < g) (n : ℕ) :
    maximum g (n+1) ≤ total g n := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨c,rfl⟩
  exact fixed_bound hg n c

theorem exponential_bounds {g : ℕ} (hg : 1 < g) :
    ∃ A > (0 : ℝ), ∃ B > (0 : ℝ), ∀ n ≥ 5,
      A * rate g ^ n ≤ (outputs g n singleCarry).ncard ∧
      (outputs g n singleCarry).ncard ≤ maximum g n ∧ (maximum g n : ℝ) ≤ B * rate g ^ n := by
  have hr := rate_pos g
  have hw := weight_pos (show g-1 < g by omega)
  have hz := weight_pos (show 0 < g by omega)
  refine ⟨weight g 0 / rate g ^ 5, div_pos hz (pow_pos hr _),
    (g : ℝ)/(weight g (g-1)*rate g), div_pos (by positivity) (mul_pos hw hr), ?_⟩
  intro n hn
  obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
  constructor
  · calc
      _ = rate g ^ m * weight g 0 := by rw [pow_add]; field_simp
      _ ≤ total g m := total_lower (by omega) m
      _ ≤ _ := by exact_mod_cast single_lower hg m
  constructor
  · exact fixed_le_max hg (m+4) _
  · have ht := total_upper g (m+4)
    have hs : (maximum g (m+5) : ℝ) ≤ total g (m+4) := by exact_mod_cast maximum_bound hg (m+4)
    have hh : (maximum g (m+5) : ℝ)*weight g (g-1) ≤ (g:ℝ)*rate g^(m+4) :=
      (mul_le_mul_of_nonneg_right hs hw.le).trans ht
    calc
      _ ≤ ((g:ℝ)*rate g^(m+4))/weight g (g-1) := (le_div_iff₀ hw).mpr hh
      _ = _ := by rw [show m+5=m+4+1 by omega, pow_succ]; field_simp; ring

theorem log_sandwich {x : ℕ → ℝ} {a b r : ℝ} (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h : ∀ᶠ n in atTop, a*r^n ≤ x n ∧ x n ≤ b*r^n) :
    Tendsto (fun n : ℕ => log (x n) / n) atTop (𝓝 (log r)) := by
  have limit (k : ℝ) (hk : 0 < k) :
      Tendsto (fun n : ℕ => log (k*r^n) / n) atTop (𝓝 (log r)) := by
    have hh := (tendsto_const_div_atTop_nhds_zero_nat (log k)).add
      (tendsto_const_nhds (x := log r) (f := atTop (α := ℕ)))
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [log_mul hk.ne' (pow_pos hr n).ne', log_pow]
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (limit a ha) (limit b hb)
  · filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (log_le_log (mul_pos ha (pow_pos hr n)) hn.1) (by positivity)
  · filter_upwards [h] with n hn
    exact div_le_div_of_nonneg_right (log_le_log ((mul_pos ha (pow_pos hr n)).trans_le hn.1) hn.2)
      (by positivity)

theorem sharp_rate {g : ℕ} (hg : 1 < g) :
    Tendsto (fun n : ℕ => log ((outputs g n singleCarry).ncard : ℝ) / n) atTop (𝓝 (log (rate g))) ∧
    Tendsto (fun n : ℕ => log (maximum g n : ℝ) / n) atTop (𝓝 (log (rate g))) := by
  obtain ⟨A,hA,B,hB,he⟩ := exponential_bounds hg
  constructor
  · apply log_sandwich hA hB (rate_pos g)
    filter_upwards [eventually_ge_atTop 5] with n hn
    obtain ⟨hl,hm,hr⟩ := he n hn
    exact ⟨hl, (Nat.cast_le.mpr hm).trans hr⟩
  · apply log_sandwich hA hB (rate_pos g)
    filter_upwards [eventually_ge_atTop 5] with n hn
    obtain ⟨hl,hm,hr⟩ := he n hn
    exact ⟨hl.trans (Nat.cast_le.mpr hm), hr⟩

end Green95OptimalCarryRate
