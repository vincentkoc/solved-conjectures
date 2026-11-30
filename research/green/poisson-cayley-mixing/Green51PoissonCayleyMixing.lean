import Green51PoissonCutComparison

/-! # Poisson mixing between all vertex subsets for one fixed-size random set -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51SlicePoissonHistogram
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise

theorem simultaneous (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    ∃ (m : ℕ) (δ : ℝ), 0<δ ∧ ∀ᶠ k in atTop,
      cut_failures (d k) (s k) lam ε⊆menu_failures (d k) (s k) m (δ*(2:ℝ)^(d k)) := by
  obtain ⟨m,hm⟩ := ((poisson_partial lam).eventually (lt_mem_nhds (show 1-ε/4<1 by linarith))).exists
  let δ := ε/(16*((m:ℝ)+1))
  have dp : 0<δ := by dsimp [δ];positivity
  have budget : ε/4+2*(m:ℝ)*(3*δ)<ε := by
    dsimp [δ];field_simp;nlinarith only [ep,mul_nonneg ep.le (show 0≤(m:ℝ) by positivity)]
  let a (k : ℕ) := direction_tag (d k)
  have live : ∀ᶠ k in atTop,s k≤2^(d k) ∧ a k≠0 := by
    filter_upwards [room,(tendsto_atTop.mp gd) 1] with k hk pos
    exact ⟨hk,tag_nonzero pos⟩
  have near : ∀ᶠ k in atTop, ∀ j∈range m,|point_probability (d k) (s k) (a k) j-poisson_mass lam j|<δ := by
    rw [eventually_all_finset];intro j _
    simpa only [Real.dist_eq,poisson_mass] using Metric.tendsto_nhds.mp (direction_probability d s a gd gs live mass j) δ dp
  refine ⟨m,δ,dp,?_⟩
  filter_upwards [live,near,(tendsto_atTop.mp (binary_growth d gd)) (1/δ),(tendsto_atTop.mp gd) 2] with k hk hnear close sz
  have large : 3≤Fintype.card (Cube (d k)) := by
    rw [show Fintype.card (Cube (d k))=2^(d k) by simp [Cube]]
    exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) sz)
  exact cut_transfer large (a k) hk.2 hl ep dp.le (by simpa [mul_comm] using (div_le_iff₀ dp).mp close)
    hm.le budget (fun j hj => (hnear j hj).le)

theorem exponential_rate (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ ∀ᶠ k in atTop,
      ((cut_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)≤
      C*exp (-c*((2:ℝ)^(d k)/(s k:ℝ))) := by
  obtain ⟨m,δ,dp,transfer⟩ := simultaneous d s gd gs room hl mass ep
  have kp : 0<2*(lam+1) := by linarith
  obtain ⟨c,C,cp,CP,event⟩ := menu_rate d s gs room kp (eventual_budget d s mass) m dp
  refine ⟨c,C,cp,CP,?_⟩
  filter_upwards [transfer,event] with k sub b
  exact (div_le_div_of_nonneg_right (show ((cut_failures (d k) (s k) lam ε).card:ℝ)≤
    (menu_failures (d k) (s k) m (δ*(2:ℝ)^(d k))).card by exact_mod_cast card_le_card sub) (by positivity)).trans b

theorem original (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (hl : 0≤lam)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun k => ((cut_failures (d k) (s k) lam ε).card:ℝ)/((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  obtain ⟨m,δ,dp,transfer⟩ := simultaneous d s gd gs room hl mass ep
  have kp : 0<2*(lam+1) := by linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (menu_limit d s gs room kp (eventual_budget d s mass) m dp) _ _
  · exact Eventually.of_forall fun k => by positivity
  filter_upwards [transfer] with k sub
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card sub) (by positivity)

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.simultaneous
#print axioms Green51PoissonCayleyMixing.exponential_rate
#print axioms Green51PoissonCayleyMixing.original
