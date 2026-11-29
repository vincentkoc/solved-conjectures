import Erdos478DyadicPrimeWindowTail

/-! # Maximal valuation estimates across a countable family of factorial-window scales -/
namespace Erdos478.LogFarey
open Finset Real Filter Topology AnchorQuotients
open scoped Classical
noncomputable section

def badLevels (Q : ℕ → ℕ → ℕ) (H K : ℕ → ℕ) (X : ℕ) := (Nat.primesLE X).filter fun p =>
  ∃ k,K p≤k ∧ 0<Q k p ∧ 0<H p ∧ 1≤(8:ℝ)^k*weightedScore 1 0 p (Q k p) (H p)

theorem maximal_cost {Q : ℕ → ℕ → ℕ} {H K : ℕ → ℕ} {X m : ℕ} (large : 1<X)
    (q : ℕ → ℕ) (h : ℕ) {C : ℝ} (cn : 0≤C)
    (cap : ∀ p∈Nat.primesLE X,sqrt (X:ℝ)≤p → m≤K p ∧ H p≤h ∧ ∀ k,Q k p≤q k)
    (weight : ∀ k,0<q k → 0<h → (8:ℝ)^k*spanCost (q k) h≤C*(1/2:ℝ)^k) :
    ((badLevels Q H K X).card:ℝ)*log X≤(sqrt X+1)*log X+2*(C*(2*(1/2:ℝ)^m)) := by
  apply PrimeSpacing.count_from_high large
  let S := (badLevels Q H K X).filter (fun p : ℕ => sqrt (X:ℝ)≤p)
  have witness (p : ℕ) (hp : p∈S) : ∃ k,K p≤k ∧ 0<Q k p ∧ 0<H p ∧
      1≤(8:ℝ)^k*weightedScore 1 0 p (Q k p) (H p) := (mem_filter.mp (mem_filter.mp hp).1).2
  let level (p : ℕ) := if hp : p∈S then (witness p hp).choose else 0
  have spec {p : ℕ} (hp : p∈S) : K p≤level p ∧ 0<Q (level p) p ∧ 0<H p ∧
      1≤(8:ℝ)^(level p)*weightedScore 1 0 p (Q (level p) p) (H p) := by
    simpa only [level,dif_pos hp] using (witness p hp).choose_spec
  have bounds {p : ℕ} (hp : p∈S) : m≤K p ∧ H p≤h ∧ ∀ k,Q k p≤q k := cap p (mem_filter.mp (mem_filter.mp hp).1).1 (mem_filter.mp hp).2
  apply union_of_scales S level (fun _ hp => (bounds hp).1.trans (spec hp).1) cn
  intro k hk
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hk
  have bd := bounds ht
  have posq := (spec ht).2.1.trans_le (bd.2.2 (level t))
  have posh := (spec ht).2.2.1.trans_le bd.2.1
  apply le_trans _ (weight _ posq posh)
  apply bounded_prime_slice (Q:=Q (level t)) (H:=H) (D:=fun _ => (8:ℝ)^(level t)) _ posq posh
    (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega : 0<X))) (by positivity)
  intro p hp
  obtain ⟨mem,eq⟩ := mem_filter.mp hp
  obtain ⟨inside,hi⟩ := mem_filter.mp mem
  have pr := (Nat.mem_primesLE.mp (mem_filter.mp inside).1).2
  exact ⟨pr,hi,(bounds mem).2.2 _,(bounds mem).2.1,le_rfl,eq ▸ (spec mem).2.2.2⟩

#print axioms maximal_cost
end
end Erdos478.LogFarey
