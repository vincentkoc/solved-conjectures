import Green58LogWeightedVariation

/-! Uniform necessary conditions for counterexamples to Green 58, including the square-root scale. -/

namespace Green58CriticalPairBounds
open Finset Real Filter Green58FiniteProfileStability Green58WeightedProfileBudget Green58LogWeightedVariation
open scoped Pointwise Topology
noncomputable section

theorem prime_of_no_composite {N : ℕ} {A B : Finset ℕ} (ha : A⊆Icc 1 N) (hb : B⊆Icc 1 N)
    (h : ¬∃ m ∈ A+B, m.Composite) : ∀ a ∈ A, ∀ b ∈ B, (a+b).Prime := by
  intro a aA b bB
  by_contra np
  have a1 := (mem_Icc.mp (ha aA)).1
  have b1 := (mem_Icc.mp (hb bB)).1
  exact h ⟨a+b,add_mem_add aA bB,⟨by omega,np⟩⟩

theorem square_root_budget {N Q : ℕ} (A B : Finset ℕ) (inA : A⊆Icc 1 N) (inB : B⊆Icc 1 N)
    (Npos : 1≤N) (cut : (N:ℝ)^(1/2:ℝ) ≤ Q) (ha : Q≤A.card) (hb : Q≤B.card)
    (h : ¬∃ m ∈ A+B, m.Composite) :
    discrepancy A B Q ≤ 5 + log 2/2 + log 4 := by
  have z := scaled A B inA inB Npos (by norm_num : (0:ℝ)<1/2) cut ha hb
    (prime_of_no_composite inA inB h)
  linarith only [z]

theorem large_weight (β M : ℝ) (b : 0<β) :
    ∀ᶠ (N : ℕ) in atTop, ∀ Q : ℕ, (N:ℝ)^β ≤ Q → M < logWeight Q := by
  have l := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have v := l.const_mul_atTop b
  filter_upwards [v.eventually_gt_atTop (M+5),eventually_ge_atTop 1] with N h n
  intro Q q
  have z := size_scale n q
  change M+5 < β*log (N:ℝ) at h
  linarith

theorem profile_049 (ε : ℝ) (he : 0<ε) :
    ∀ᶠ (N : ℕ) in atTop, ∀ A ⊆ Icc 1 N, ∀ B ⊆ Icc 1 N,
      (N:ℝ)^(0.49:ℝ) ≤ A.card → (N:ℝ)^(0.49:ℝ) ≤ B.card →
      (∃ m ∈ A+B, m.Composite) ∨
        ∀ Q : ℕ, (N:ℝ)^(0.49:ℝ) ≤ Q → Q ≤ min A.card B.card →
          discrepancy A B Q/logWeight Q ≤ 1/49+ε ∧
          total A B Q/logWeight Q ≤ 1/14+ε := by
  let C : ℝ := 5 + (0.49:ℝ)*(log 2+2*log 4)
  have C0 : 0<C := by dsimp [C]; positivity
  have ep : 0 < (0.49:ℝ)*ε := by positivity
  filter_upwards [large_weight (0.49:ℝ) (C/(0.49*ε)) (by norm_num),
    eventually_ge_atTop 1] with N wt Npos
  intro A inA B inB _ _
  by_cases comp : ∃ m ∈ A+B,m.Composite
  · exact Or.inl comp
  right
  intro Q cut minh
  have a := minh.trans (min_le_left _ _)
  have b := minh.trans (min_le_right _ _)
  have n : (0:ℝ)<N := by exact_mod_cast (by omega : 0<N)
  have qp : 0<Q := by exact_mod_cast (rpow_pos_of_pos n (0.49:ℝ)).trans_le cut
  have z := scaled A B inA inB Npos (by norm_num : (0:ℝ)<0.49) cut a b
    (prime_of_no_composite inA inB comp)
  have w := wt Q cut
  have w0 := (div_pos C0 ep).trans w
  have cw := (div_lt_iff₀ ep).mp w
  have chi : discrepancy A B Q/logWeight Q ≤ 1/49+ε/2 := by
    apply (div_le_iff₀ w0).mpr
    dsimp only [C] at cw
    nlinarith only [cw,z]
  have v := normalized A B (card_pos.mp (qp.trans_le a)) (card_pos.mp (qp.trans_le b)) Q w0
  refine ⟨by linarith, ?_⟩
  by_contra! hv
  have strict := sq_lt_sq' (by linarith : -(total A B Q/logWeight Q)<1/14+ε) hv
  nlinarith only [v,chi,strict,sq_nonneg ε,he]

#print axioms Green58CriticalPairBounds.prime_of_no_composite
#print axioms Green58CriticalPairBounds.square_root_budget
#print axioms Green58CriticalPairBounds.large_weight
#print axioms Green58CriticalPairBounds.profile_049

end
end Green58CriticalPairBounds
