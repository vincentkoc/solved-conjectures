import Green33AbelianDefectBudgets
import Green33MaximalOrders

/-! The ordinary Graham–Sloane maximum order misses k²/2 by an amount
diverging in natural density over size budgets. -/
namespace Green33AbelianDefect
open Finset Filter Green33MaximalOrders
open scoped Topology Pointwise Classical

/-- The at-most-size ordinary cyclic maximum either vanishes or is attained. -/
theorem ordinary_maximum_attained (k:ℕ) : maxOrder false k=0 ∨
    ∃ N:ℕ+,N.val=maxOrder false k ∧ ∃ A:Finset (ZMod N),A.card≤k ∧ Covers false A := by
  classical
  generalize eq:maxOrder false k=m
  by_cases empty:m=0
  · exact Or.inl empty
  · unfold maxOrder at eq
    have value:=(Nat.findGreatest_eq_iff.mp eq).2.1 empty
    change m=0 ∨ ∃ N:ℕ+,N.val=m ∧ ∃ A:Finset (ZMod N),A.card≤k ∧ Covers false A at value
    exact value

noncomputable def nearMaximumCount (H K:ℕ):ℕ:=
  ((range K).filter fun k=>k^2≤2*maxOrder false k+H).card

/-- For every fixed gap H, the fraction of budgets k through K with
k² ≤ 2 n_delta(k)+H tends to zero; maxOrder uses the at-most-k convention. -/
theorem cyclic_maximum_density (H:ℕ) :
    Tendsto (fun K:ℕ=>(nearMaximumCount H K:ℝ)/K) atTop (𝓝 0) := by
  have zero:Tendsto (fun K:ℕ=>((H+1:ℕ):ℝ)/K) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.const_div_atTop _
  have cap:=(budget_density_zero H).add zero
  rw [zero_add] at cap
  apply squeeze_zero' (Eventually.of_forall fun _=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ cap
  apply Eventually.of_forall
  intro K
  have sub:(range K).filter (fun k=>k^2≤2*maxOrder false k+H)⊆
      (range K).filter (budgetOccurs H)∪range (H+1) := by
    intro k hk
    obtain ⟨idx,near⟩:=mem_filter.mp hk
    rcases ordinary_maximum_attained k with empty|⟨N,ord,A,small,cover⟩
    · apply mem_union_right
      rw [empty,mul_zero,zero_add] at near
      have ksq:k≤k^2:=Nat.le_self_pow (by decide) _
      exact mem_range.mpr (by omega)
    · apply mem_union_left
      rw [←ord] at near
      have sq:=Nat.pow_le_pow_left small 2
      exact mem_filter.mpr ⟨idx,A.card,small,N.val,⟨ZMod N,inferInstance,inferInstance,inferInstance,
        A,covers_false_iff.mp cover,rfl,ZMod.card _,sq.trans near⟩,near⟩
  have raw:=(card_le_card sub).trans (card_union_le ..)
  rw [card_range] at raw
  have lifted:(nearMaximumCount H K:ℝ)≤(budgetCount H K:ℝ)+((H+1:ℕ):ℝ) := by exact_mod_cast raw
  simpa only [Pi.add_apply,add_div] using div_le_div_of_nonneg_right lifted (Nat.cast_nonneg (α:=ℝ) K)

#print axioms cyclic_maximum_density
end Green33AbelianDefect
