import HosoyaTowerTruncation
import Mathlib.Topology.MetricSpace.Cauchy

/-! Finite exceptions and a small exceptional prime set control arbitrary Boolean statistics. -/
namespace Arxiv.«2211.10788».ProgressionDensities
open Finset Filter Topology PrimaryObstructions
open scoped Classical
noncomputable section

theorem share_distance {A B E : ℕ → Prop} (T X : ℕ)
    (agree : ∀ p, p.Prime → T<p → ¬E p → (A p ↔ B p)) :
    dist (share A X) (share B X) ≤ ((T+1:ℕ):ℝ)/X.primeCounting+share E X := by
  have bound (P Q : ℕ → Prop) (same : ∀ p, p.Prime → T<p → ¬E p → P p → Q p) :
      share P X ≤ share Q X+((T+1:ℕ):ℝ)/X.primeCounting+share E X := by
    let a := X.primesLE.filter P
    let b := X.primesLE.filter Q
    let e := X.primesLE.filter E
    have cover : a ⊆ b∪range (T+1)∪e := by
      intro p hp
      obtain ⟨px,pr⟩ := mem_filter.mp hp
      by_cases exc : E p
      · exact mem_union_right _ (mem_filter.mpr ⟨px,exc⟩)
      by_cases small : p≤T
      · exact mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega)))
      exact mem_union_left _ (mem_union_left _ (mem_filter.mpr
        ⟨px,same p (Nat.prime_of_mem_primesLE px) (lt_of_not_ge small) exc pr⟩))
    have count := (card_le_card cover).trans ((card_union_le ..).trans
      (Nat.add_le_add_right (card_union_le b (range (T+1))) _))
    rw [card_range] at count
    unfold share
    rw [←add_div,←add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast count) (Nat.cast_nonneg _)
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith only [bound A B (fun p hp high ok => (agree p hp high ok).mp),
    bound B A (fun p hp high ok => (agree p hp high ok).mpr)]

theorem density_of_approximations (f : ℕ → ℝ)
    (approximation : ∀ ε : ℝ, 0<ε → ∃ c : ℝ, ∀ᶠ X in atTop, dist (f X) c < ε) :
    ∃ c : ℝ, Tendsto f atTop (𝓝 c) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε pos
  obtain ⟨c,near⟩ := approximation (ε/2) (half_pos pos)
  obtain ⟨N,after⟩ := eventually_atTop.mp near
  refine ⟨N,fun n hn m hm => ?_⟩
  linarith [after n hn,after m hm,dist_triangle_right (f n) (f m) c]

#print axioms share_distance
#print axioms density_of_approximations
end
end Arxiv.«2211.10788».ProgressionDensities
