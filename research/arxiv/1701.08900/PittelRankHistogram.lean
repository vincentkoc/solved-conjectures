import PittelRankPatternWeights

/-! Exact binomial expansion on the original complete uniform profile space. -/

set_option pp.fullNames true
open Finset StableMarriage.Unbalanced

namespace Arxiv.«1701.08900».RankPatterns

theorem coefficient_zero {n k : ℕ} (h : n^2 < k) (f : ℕ → ℝ) :
    coefficient n k f=0 := by
  classical
  have hempty : IsEmpty {r : Rows n (Fin k) // Covers r} := by
    constructor
    intro r
    have he : support r.val=univ := by ext w; simp [mem_support,r.property w]
    have H := support_card_le r.val
    rw [he,card_univ,Fintype.card_fin] at H
    omega
  simp [coefficient]

theorem rows_card (n m : ℕ) : Fintype.card (Rows n (Fin m))=(m.descFactorial n)^n := by
  simp [Rows,Fintype.card_embedding_eq]

theorem sum_weights (n m : ℕ) (f : ℕ → ℝ) :
    ∑ r : Rows n (Fin m), weight f r =
      ∑ k ∈ range (n^2+1), (m.choose k:ℝ)*coefficient n k f := by
  classical
  rw [←Fintype.sum_fiberwise (@support n (Fin m)) (weight f)]
  trans ∑ s : Finset (Fin m), coefficient n s.card f
  · apply sum_congr rfl
    intro s _
    convert! fibre_weight (n:=n) s f using 3
  have H := sum_powerset_apply_card (coefficient n · f) (x:=@univ (Fin m) _)
  simp only [powerset_univ,card_univ,Fintype.card_fin,nsmul_eq_mul] at H
  rw [H]
  apply sum_congr_of_eq_on_inter
  · intro k ha hb
    simp only [mem_range,not_lt] at ha hb
    rw [coefficient_zero (by omega),mul_zero]
  · intro k ha hb
    simp only [mem_range,not_lt] at ha hb
    simp [Nat.choose_eq_zero_of_lt (show m<k by omega)]
  · intros; rfl

theorem histogram {n m : ℕ} (h : n ≤ m) (f : ℕ → ℝ) :
    avg (fun p : Profile n m => f (numStableMatchings p)) =
      (∑ k ∈ range (n^2+1), (m.choose k:ℝ)*coefficient n k f) / (m.descFactorial n:ℝ)^n := by
  rw [profile_average h]
  trans avg (fun r : Rows n (Fin m) => weight f r)
  · congr 1
    funext r
    unfold weight
    congr 1
    apply Subsingleton.elim
  unfold avg
  rw [rows_card,sum_weights,Nat.cast_pow]

#print axioms Arxiv.«1701.08900».RankPatterns.coefficient_zero
#print axioms Arxiv.«1701.08900».RankPatterns.histogram

end Arxiv.«1701.08900».RankPatterns
