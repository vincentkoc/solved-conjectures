import Green51PrescribedHistogramVariation

/-! # Uniform exponential approximation of a row-regular incidence histogram -/

open scoped Pointwise

open Finset Filter Topology Real Green51SlicePoissonHistogram
namespace Green51CrossSumProfiles
open scoped Classical

theorem variation_tail {V W : Type*} [DecidableEq V] (E : Finset V) (Y : Finset W) (H : W→Finset V)
    (yp : Y.Nonempty) {a b c h : ℕ} (room : b≤E.card) (cut : h≤b) (regular : ∀ y∈Y,H y⊆E ∧ (H y).card=a)
    (degree : ∀ x∈E,(column Y H x).card≤c) {K η ε δ τ lam : ℝ} (hl : 0≤lam)
    (cap : (b:ℝ)*c≤K*Y.card) (kp : 0≤K) (hp : 0≤η) (tilt : 2*η*K≤1) (error : 8*η*K^2≤τ)
    (tp : 0<τ) (eps : δ+4*h*τ<ε) (mass : 1-δ≤∑ j∈range h,poisson_mass lam j)
    (approx : ∀ j∈range h, |atom E.card a b j-poisson_mass lam j|≤τ) :
    ((away_from_poisson E Y H b lam ε).card:ℝ)/(E.card.choose b:ℝ)≤2*h*exp (-(η*τ/2)*b) := by
  have sub := finite_test E Y H hl tp eps mass approx
  have raw : ((away_from_poisson E Y H b lam ε).card:ℝ)≤∑ j∈range h,((atom_failures E Y H a b j τ).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  calc _ ≤ _ := div_le_div_of_nonneg_right raw (by positivity : (0:ℝ)≤E.card.choose b)
       _ = _ := sum_div ..
       _ ≤ ∑ _j∈range h,2*exp (-(η*τ/2)*b) := sum_le_sum fun j hj =>
         atom_tail E Y H yp room ((mem_range.mp hj).le.trans cut) regular degree cap kp hp tilt error
       _ = _ := by simp;ring

theorem approximation_parameters {lam ε : ℝ} (ep : 0<ε) (N a b : ℕ→ℕ)
    (gn : Tendsto N atTop atTop) (ga : Tendsto a atTop atTop) (gb : Tendsto b atTop atTop)
    (room : ∀ᶠ k in atTop,a k≤N k ∧ b k≤N k) (mass : Tendsto (fun k => (a k:ℝ)*b k/N k) atTop (𝓝 lam)) :
    ∃ h : ℕ, ∃ τ : ℝ,0<τ ∧ ε/2+4*h*τ<ε ∧
      1-ε/2≤∑ j∈range h,poisson_mass lam j ∧
      ∀ᶠ k in atTop,h≤b k ∧ ∀ j∈range h,|atom (N k) (a k) (b k) j-poisson_mass lam j|≤τ := by
  have high := (poisson_partial lam).eventually_const_lt (show 1-ε/2<1 by linarith)
  obtain ⟨h,good⟩ := high.exists
  let τ := ε/(16*((h:ℝ)+1))
  have tp : 0<τ := by dsimp [τ];positivity
  have eq : 16*((h:ℝ)+1)*τ=ε := by dsimp [τ];field_simp
  refine ⟨h,τ,tp,by nlinarith only [eq,ep,tp],good.le,?_⟩
  have all (j : ℕ) : ∀ᶠ k in atTop,|atom (N k) (a k) (b k) j-poisson_mass lam j|≤τ := by
    have lim := marginal_limit N a b gn ga gb room mass j
    have p := (Metric.tendsto_nhds.mp lim τ tp)
    filter_upwards [p] with k hk using (show |atom (N k) (a k) (b k) j-poisson_mass lam j|<τ by
      simpa [Real.dist_eq,poisson_mass] using hk).le
  filter_upwards [(tendsto_atTop.mp gb) h,(range h).eventually_all.mpr (fun j _ => all j)] with k h1 h2 using ⟨h1,h2⟩

end Green51CrossSumProfiles

#print axioms Green51CrossSumProfiles.variation_tail
#print axioms Green51CrossSumProfiles.approximation_parameters
