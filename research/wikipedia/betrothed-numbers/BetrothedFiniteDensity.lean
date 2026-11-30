import Mathlib

/-! Finite covers and vanishing relative counts. -/
namespace BetrothedNumbers.ParitySieve

open Finset Filter
open scoped Topology

noncomputable def sample (P : ℕ → Prop) (N : ℕ) : Finset ℕ := by
  classical
  exact (range N).filter P

theorem mem_sample {P : ℕ → Prop} {N n : ℕ} : n ∈ sample P N ↔ n<N ∧ P n := by
  classical
  simp [sample]

def Rare (P : ℕ → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ((sample P N).card : ℝ) ≤ ε*N

theorem cover_bound {P A B : ℕ → Prop} (h : ∀ n, P n → A n ∨ B n) (N : ℕ) :
    (sample P N).card ≤ (sample A N).card+(sample B N).card := by
  classical
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro n hn
  obtain ⟨lo,hp⟩ := mem_sample.mp hn
  rcases h n hp with a|b
  · exact mem_union_left _ (mem_sample.mpr ⟨lo,a⟩)
  · exact mem_union_right _ (mem_sample.mpr ⟨lo,b⟩)

theorem rare_finite (S : Finset ℕ) (P : ℕ → ℕ → Prop) (h : ∀ p∈S, Rare (P p)) :
    Rare (fun n => ∃ p∈S, P p n) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro ε pos
    filter_upwards with N
    simp [sample,mul_nonneg pos.le]
  | @insert p S fresh ih =>
    intro ε pos
    have a := h p (mem_insert_self ..) (ε/2) (by positivity)
    have b := ih (fun q hq => h q (mem_insert_of_mem hq)) (ε/2) (by positivity)
    filter_upwards [a,b] with N u v
    have bound := cover_bound (P:=fun n => ∃ q∈insert p S,P q n) (A:=P p)
      (B:=fun n => ∃ q∈S,P q n) (by
        rintro n ⟨q,hq,hm⟩
        rcases mem_insert.mp hq with rfl|old
        · exact Or.inl hm
        · exact Or.inr ⟨q,old,hm⟩) N
    have real := Nat.cast_le (α:=ℝ).mpr bound
    push_cast at real
    linarith

theorem rare_density {P : ℕ → Prop} (h : Rare P) :
    Tendsto (fun N : ℕ => ((sample P N).card:ℝ)/N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  filter_upwards [h (ε/2) (by positivity),eventually_gt_atTop (0:ℕ)] with N bound big
  have hn : 0 < (N:ℝ) := by exact_mod_cast big
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  exact ((div_le_iff₀ hn).mpr bound).trans_lt (by linarith)

#print axioms BetrothedNumbers.ParitySieve.mem_sample
#print axioms BetrothedNumbers.ParitySieve.cover_bound
#print axioms BetrothedNumbers.ParitySieve.rare_finite
#print axioms BetrothedNumbers.ParitySieve.rare_density

end BetrothedNumbers.ParitySieve
