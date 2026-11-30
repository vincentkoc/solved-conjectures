import Green32UniformGapSchedules

/-! # Uniform threshold for all prescribed menus of nonzero directions -/

namespace Green32DirectionMenuLaw

open Finset Filter Real Green32LogMenuScale Green32DilateMaxGapCertificate
open scoped Topology Classical

theorem below {c ε : ℝ} (cp : 0<c) (c1 : c<1) (ep : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      ∀ I : Finset (ZMod p), I.Nonempty → (0:ZMod p)∉I →
        1-ε ≤ chance I (window c p I.card) p.sqrt := by
  have lo := Green32PolynomialGapCosts.limit c1
  obtain ⟨B,hB⟩ := eventually_atTop.mp (lo.eventually_le_const (by linarith : 1<1+ε))
  filter_upwards [envelope (max B (1/c))] with p ok
  intro hp; letI : Fact p.Prime := ⟨hp⟩
  intro I nonempty nz
  have u : I.card≤p := by simpa using card_le_univ I
  obtain ⟨kp,large,one,big,twice⟩ := ok I.card (card_pos.mpr nonempty) u
  let x := logMass p I.card
  let F := chance I (window c p I.card) p.sqrt
  have early := (le_max_right B (1/c)).trans large
  have scaled : 1≤c*x := by simpa [mul_comm] using (div_le_iff₀ cp).mp early
  have a : 1≤F*Green32PolynomialGapCosts.cost c x :=
    Green32UniformGapSchedules.low I (fun d hd eq => nz (eq ▸ hd)) nonempty cp c1.le kp big twice scaled
  have b := hB x ((le_max_left B (1/c)).trans large)
  have low : 0≤F := by dsimp [F,chance];positivity
  have high : F≤1 := Green32ArcEntranceCounting.probability_le_one ..
  nlinarith only [a,mul_le_mul_of_nonneg_left b low,mul_le_mul_of_nonneg_right high ep.le]

theorem above {c ε : ℝ} (cp : 1<c) (ep : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime, letI : Fact p.Prime := ⟨hp⟩
      ∀ I : Finset (ZMod p), I.Nonempty → (0:ZMod p)∉I →
        chance I (window c p I.card) p.sqrt ≤ ε := by
  have e := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 0 (c-1) (by linarith)
  have lim : Tendsto (fun x : ℝ => 6*exp 2*exp (-(c-1)*x)) atTop (𝓝 0) := by
    simpa [mul_assoc] using (tendsto_const_nhds (x := 6*exp 2)).mul e
  obtain ⟨B,hB⟩ := eventually_atTop.mp (lim.eventually_le_const ep)
  filter_upwards [envelope (max B c)] with p ok
  intro hp; letI : Fact p.Prime := ⟨hp⟩
  intro I nonempty nz
  have u : I.card≤p := by simpa using card_le_univ I
  obtain ⟨kp,large,one,big,twice⟩ := ok I.card (card_pos.mpr nonempty) u
  exact (Green32UniformGapSchedules.high I (fun d hd eq => nz (eq ▸ hd)) nonempty cp kp big
    ((le_max_right B c).trans large)).trans (hB _ ((le_max_left B c).trans large))

end Green32DirectionMenuLaw

#print axioms Green32DirectionMenuLaw.below
#print axioms Green32DirectionMenuLaw.above
