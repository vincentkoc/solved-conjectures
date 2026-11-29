import CunninghamPolylogPrefixCounts

/-! The exceptional-set exponent for prime prefixes of any fixed positive power length. -/

namespace CunninghamChain.CyclicSieve

open Filter Real Topology

/-- Any fixed positive length exponent gives a seed count at most
(N+1)^(3/4+ε) for either sign and every 0<ε<1/4. -/
theorem polynomial_prefix_power_saving {a ε : ℝ} (ap : 0<a) (ep : 0<ε) (small : ε<1/4) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Bool) (l : ℕ), ((N:ℝ)+1)^a ≤ l →
      (primePrefixSeedCount b l N : ℝ) ≤ ((N:ℝ)+1)^(3/4+ε) ∧
      (exactChainCount (if b then IsFirstKindChainOfLength else IsSecondKindChainOfLength) l N : ℝ) ≤
        ((N:ℝ)+1)^(3/4+ε) := by
  let B := 2 + 1/(4*ε)
  have hb : 1<B := by dsimp [B]; linarith [show 0<(1:ℝ)/(4*ε) by positivity]
  have cut : 1/4-ε < (B-1)/(4*B) := by
    apply (lt_div_iff₀ (by linarith : 0<4*B)).mpr
    dsimp [B]; field_simp; nlinarith
  have H := polylog_prefix_power_saving hb (sub_pos.mpr small) cut
  have T : Tendsto (fun N : ℕ => (N:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have budget := (isLittleO_log_rpow_rpow_atTop B ap).bound (by norm_num : (0:ℝ)<1)
  filter_upwards [H,T.eventually budget] with N bound le
  intro b l hl
  have pos : 0 < (N:ℝ)+1 := by positivity
  have ln : 0 ≤ log ((N:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg ln _),
    abs_of_nonneg (rpow_nonneg pos.le _),one_mul] at le
  have idx : ⌊(log ((N:ℝ)+1))^B⌋₊ ≤ l := Nat.floor_le_of_le (le.trans hl)
  simpa only [show 1-(1/4-ε)=3/4+ε by ring] using bound b l idx

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.polynomial_prefix_power_saving
