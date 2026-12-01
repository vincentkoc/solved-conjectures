import Green91UniformTranscriptTail

/-! # The sum of the absolute revealed margins, uniformly over output partitions -/

open Finset Green91FairTranscriptBudget Green91UniformTranscriptTail
open scoped Classical

namespace Green91RevealedMarginBudget

variable {E O V : Type*} [Fintype V] [DecidableEq V]

def parity (a b : Bool) : ℝ := if a = b then 1 else -1

def dual (a b : E → V) (s τ : V → Bool) (e : E) : ℝ :=
  (bit (τ (a e)) + bit (τ (b e))) * parity (s (a e)) (s (b e))

def weight (a b : E → V) (s : V → Bool) (v : V) (e : E) : ℝ :=
  let p := parity (s (a e)) (s (b e))
  (if a e = v then p else 0) + (if b e = v then p else 0)

omit [Fintype V] [DecidableEq V] in
theorem dual_bounded (a b : E → V) (s τ : V → Bool) (e : E) :
    |dual a b s τ e| ≤ 2 := by
  unfold dual parity
  cases τ (a e) <;> cases τ (b e) <;> split <;> norm_num [bit]

theorem dual_score (a b : E → V) (s τ : V → Bool) (h : List (E × Bool)) :
    score (dual a b s τ) h = ∑ v, bit (τ v) * score (weight a b s v) h := by
  induction h with
  | nil => simp [score]
  | cons y h ih =>
    obtain ⟨e,ans⟩ := y
    have step (c : E → ℝ) : score c ((e,ans)::h) = c e * bit ans + score c h := by
      simp [score]
    simp_rw [step,mul_add]
    rw [Finset.sum_add_distrib,ih]
    congr 1
    simp only [weight,add_mul,mul_add,Finset.sum_add_distrib,ite_mul,
      mul_ite,mul_zero,zero_mul]
    simp [dual,Finset.sum_ite_eq,add_mul,mul_assoc]

theorem norm_is_score (a b : E → V) (s : V → Bool) (h : List (E × Bool)) :
    ∃ τ : V → Bool, ∑ v, |score (weight a b s v) h| = score (dual a b s τ) h := by
  classical
  use fun v => decide (0 ≤ score (weight a b s v) h)
  rw [dual_score]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hp : 0 ≤ score (weight a b s v) h
  · simp [hp,bit,abs_of_nonneg]
  · simp [hp,bit,abs_of_neg (lt_of_not_ge hp)]

theorem revealed_tail (T : Tree E O) (a b : E → V) (t B : ℝ) (ht : 0 ≤ t) :
    avg T (fun h _ => flag (∃ s : V → Bool, B ≤ ∑ v, |score (weight a b s v) h|)) [] ≤
      (4 : ℝ) ^ Fintype.card V * Real.exp (2*(depth T : ℝ)*t^2-t*B) := by
  classical
  let c (p : (V → Bool) × (V → Bool)) := dual a b p.1 p.2
  have hc (p : (V → Bool) × (V → Bool)) (_ : p ∈ Finset.univ) := dual_bounded a b p.1 p.2
  have h := union_tail T Finset.univ c hc t B ht
  have hm (l : List (E × Bool)) (_ : O) :
      flag (∃ s : V → Bool, B ≤ ∑ v, |score (weight a b s v) l|) ≤
      flag (∃ i ∈ Finset.univ, B ≤ score (c i) l) := by
    unfold flag
    by_cases H : ∃ s : V → Bool, B ≤ ∑ v, |score (weight a b s v) l|
    · obtain ⟨s,hs⟩ := H
      obtain ⟨τ,hτ⟩ := norm_is_score a b s l
      have hi : ∃ i ∈ Finset.univ, B ≤ score (c i) l :=
        ⟨(s,τ),Finset.mem_univ _,hτ ▸ hs⟩
      rw [if_pos hi, if_pos (show ∃ s : V → Bool, B ≤ ∑ v, |score (weight a b s v) l| from ⟨s,hs⟩)]
    · rw [if_neg H]
      split <;> norm_num
  apply (avg_mono T hm []).trans (h.trans_eq ?_)
  congr 1
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_pow]
  norm_num

#print axioms revealed_tail
end Green91RevealedMarginBudget
