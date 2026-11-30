import Green55SharpRankSpectrum

/-! # Exact rank-limited optimum and failure of dimension-free rank control -/

open Filter Green55SplitPhaseCharacters Green55BilinearRankTransport Green55SharpRankSpectrum
open scoped Topology

namespace Green55BoundedRankObstruction

variable {p : ℕ} [Fact p.Prime]

/-- Allow arbitrary one-bounded one-variable factors and a bilinear map of rank at most `r`. -/
def values (p r s : ℕ) [Fact p.Prime] : Set ℝ :=
  {u | ∃ (T : Bil (p := p) (V p ((r+s)+(r+s)))) (a b c : V p ((r+s)+(r+s)) → ℂ),
    Module.finrank (ZMod p) T.range ≤ r ∧ (∀ x, ‖a x‖ ≤ 1) ∧ (∀ x, ‖b x‖ ≤ 1) ∧
    (∀ x, ‖c x‖ ≤ 1) ∧ u = ‖testValue (witness p (r+s)) T a b c‖^2}

theorem exact_maximum (hp : p ≠ 2) (r s : ℕ) :
    IsGreatest (values p r s) ((p:ℝ)^s)⁻¹ := by
  have hp₀ : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpos : 0 < (p:ℝ)^s := pow_pos hp₀ _
  constructor
  · obtain ⟨T,a,b,c,hr,ha,hb,hc,he⟩ := attained hp r s
    exact ⟨T,a,b,c,hr,fun x => (ha x).le,fun x => (hb x).le,fun x => (hc x).le,
      by rw [inv_eq_one_div,div_eq_iff hpos.ne',mul_comm]; exact he.symm⟩
  · rintro u ⟨T,a,b,c,hr,ha,hb,hc,rfl⟩
    rw [inv_eq_one_div,le_div_iff₀ hpos,mul_comm]
    exact cap _ _ _ hr _ _ _ ha hb hc

/-- Any fixed positive correlation fails for every rank budget once the gap
between the half-dimension and the budget is large enough. -/
theorem escapes {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s : ℕ in atTop, ∀ r : ℕ,
      statistic (witness p (r+s)) = 1 ∧
      ∀ (T : Bil (p := p) (V p ((r+s)+(r+s)))), Module.finrank (ZMod p) T.range ≤ r →
        ∀ a b c, (∀ x, ‖a x‖ ≤ 1) → (∀ x, ‖b x‖ ≤ 1) → (∀ x, ‖c x‖ ≤ 1) →
          ‖testValue (witness p (r+s)) T a b c‖ < ε := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hs := (tendsto_pow_atTop_atTop_of_one_lt hp).eventually_gt_atTop (1/ε^2)
  filter_upwards [hs] with s hlarge
  intro r
  refine ⟨unit_score _,?_⟩
  intro T hr a b c ha hb hc
  by_contra! h
  have h2 := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2)
    (show 0 ≤ (p:ℝ)^s by positivity)).trans (cap r s T hr a b c ha hb hc)
  exact (not_lt_of_ge h2) ((div_lt_iff₀ (sq_pos_of_pos hε)).mp hlarge)

end Green55BoundedRankObstruction

#print axioms Green55BoundedRankObstruction.exact_maximum
#print axioms Green55BoundedRankObstruction.escapes
