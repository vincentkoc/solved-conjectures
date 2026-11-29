import Green51FibreIntervalCovers
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! # The attainable singleton frequencies include a closed copy of Cantor space -/

open Set Filter Topology
namespace Green51FibreLaws

private theorem eventually_prefix (b : ℕ → Bool) (n : ℕ) :
    ∀ᶠ c in 𝓝 b, ∀ i < n,c i=b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have same : ∀ᶠ c in 𝓝 b,c n=b n := (continuousAt_apply n b).tendsto
      ((isOpen_discrete ({b n}:Set Bool)).mem_nhds (mem_singleton _))
    filter_upwards [ih,same] with c hc hn i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
    · exact hc i h
    · exact hn

theorem continuous_limit : Continuous singletonLimit := by
  apply continuous_iff_continuousAt.mpr
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨j,hj⟩ := ((budget_vanishes b).eventually (gt_mem_nhds pos)).exists
  filter_upwards [eventually_prefix b j] with c hc
  obtain ⟨eb,er⟩ := prefix_agree hc
  have bc : budget c j=budget b j := by simp [budget,slots,eb]
  obtain ⟨lc,uc⟩ := limit_error c j
  obtain ⟨lb,ub⟩ := limit_error b j
  rw [er,bc] at uc
  rw [er] at lc
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩

theorem cantor_embedding : IsClosedEmbedding singletonLimit :=
  continuous_limit.isClosedEmbedding singleton_injective

end Green51FibreLaws
#print axioms Green51FibreLaws.cantor_embedding
