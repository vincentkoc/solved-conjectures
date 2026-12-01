import Mathlib

/-! Deterministic aggregation of independent scores from a randomized reporting rule. -/
noncomputable section
namespace Green92ConfidenceConversion
open Finset
open scoped Classical

variable {α β Ω : Type*} [Fintype β] [Nonempty β] [Fintype Ω]

def decode (k : ℕ) (A : α → β → ℝ) (z : Fin (2*k) → α) : β := by
  classical
  exact if h : ∃ x, (k:ℝ) < ∑ i, A (z i) x then h.choose else Classical.choice inferInstance

omit [Nonempty β] in
theorem score_pair (A : α → β → ℝ) (pos : ∀ z x, 0 ≤ A z x) (norm : ∀ z, ∑ x, A z x=1)
    (z : α) {x y : β} (ne : x≠y) : A z x + A z y ≤ 1 := by
  classical
  rw [← norm z]
  calc
    _ = ∑ b ∈ ({x,y} : Finset β), A z b := by simp [ne]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => pos z i)

theorem missed_score (k : ℕ) (A : α → β → ℝ) (pos : ∀ z x, 0 ≤ A z x) (norm : ∀ z, ∑ x, A z x=1)
    (z : Fin (2*k) → α) {x : β} (miss : decode k A z≠x) : ∑ i, A (z i) x ≤ k := by
  classical
  by_contra! hx
  have h : ∃ b, (k:ℝ) < ∑ i, A (z i) b := ⟨x,hx⟩
  have hy : (k:ℝ) < ∑ i, A (z i) (decode k A z) := by simpa [decode,h] using h.choose_spec
  have total : ∑ i, (A (z i) (decode k A z)+A (z i) x) ≤ ∑ _i : Fin (2*k), (1:ℝ) :=
    sum_le_sum fun i _ => score_pair A pos norm (z i) miss
  rw [sum_add_distrib] at total
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.cast_mul,Nat.cast_ofNat] at total
  linarith

theorem score_weight (p : ℝ) (lo : 0≤p) (hi : p≤1) : (1/2:ℝ)^p ≤ 1-p/2 := by
  have h := Real.geom_mean_le_arith_mean2_weighted (show 0≤1-p by linarith) lo
    (show (0:ℝ)≤1 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (show 1-p+p=1 by ring)
  rw [Real.one_rpow,one_mul] at h
  linarith

theorem error_weight (k : ℕ) (A : α → β → ℝ) (pos : ∀ z x, 0 ≤ A z x) (norm : ∀ z, ∑ x, A z x=1)
    (obs : Ω → α) (x : β) :
    (((univ.filter fun u : Fin (2*k) → Ω => decode k A (fun i => obs (u i))≠x).card:ℝ) *
      (1/2:ℝ)^k) ≤ (∑ w : Ω, (1-A (obs w) x/2))^(2*k) := by
  classical
  have top (w : Ω) : A (obs w) x ≤ 1 := by
    rw [← norm (obs w)]
    exact single_le_sum (fun i _ => pos (obs w) i) (mem_univ x)
  have point (u : Fin (2*k) → Ω) :
      (if decode k A (fun i => obs (u i))≠x then (1/2:ℝ)^k else 0) ≤
        ∏ i, (1-A (obs (u i)) x / 2) := by
    by_cases h : decode k A (fun i => obs (u i))≠x
    · rw [if_pos h]
      have m := missed_score k A pos norm _ h
      calc
        (1/2:ℝ)^k = (1/2:ℝ)^(k:ℝ) := (Real.rpow_natCast ..).symm
        _ ≤ (1/2:ℝ)^(∑ i, A (obs (u i)) x) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) m
        _ = ∏ i, (1/2:ℝ)^(A (obs (u i)) x) := Real.rpow_sum_of_pos (by norm_num) _ _
        _ ≤ _ := prod_le_prod (fun _ _ => by positivity)
          (fun i _ => score_weight _ (pos _ _) (top _))
    · rw [if_neg h]
      exact prod_nonneg fun i _ => by linarith [top (u i)]
  have sumBd := sum_le_sum (s := univ) (fun u _ => point u)
  have factor := Fintype.prod_sum (fun (_ : Fin (2*k)) (w : Ω) => 1-A (obs w) x/2)
  rw [← factor] at sumBd
  simpa only [sum_ite, sum_const_zero, add_zero, sum_const,nsmul_eq_mul,
    prod_const,card_univ,Fintype.card_fin] using sumBd

theorem forty_blocks (A : α → β → ℝ) (pos : ∀ z x, 0 ≤ A z x) (norm : ∀ z, ∑ x, A z x=1)
    (obs : Ω → α) (x : β) (success : (2/3:ℝ)*Fintype.card Ω ≤ ∑ w, A (obs w) x) :
    10 * ((univ.filter fun u : Fin 40 → Ω => decode 20 A (fun i => obs (u i))≠x).card:ℝ)
      ≤ (Fintype.card Ω : ℝ)^40 := by
  classical
  have h := error_weight 20 A pos norm obs x
  have w : (∑ a, (1-A (obs a) x/2)) ≤ (Fintype.card Ω : ℝ)*(2/3) := by
    rw [sum_sub_distrib,← sum_div]
    simp only [sum_const,card_univ,nsmul_eq_mul,mul_one]
    linarith
  have nonneg : 0 ≤ ∑ a, (1-A (obs a) x / 2) := by
    apply sum_nonneg
    intro a _
    have hA : A (obs a) x ≤ 1 := by rw [← norm (obs a)];exact single_le_sum (fun i _ => pos _ i) (mem_univ x)
    linarith
  have z := h.trans (pow_le_pow_left₀ nonneg w (2*20))
  rw [mul_pow] at z
  norm_num at z ⊢
  have nonnegative : 0 ≤ (Fintype.card Ω : ℝ)^40 := by positivity
  linarith

#print axioms Green92ConfidenceConversion.decode
#print axioms Green92ConfidenceConversion.score_pair
#print axioms Green92ConfidenceConversion.missed_score
#print axioms Green92ConfidenceConversion.score_weight
#print axioms Green92ConfidenceConversion.error_weight
#print axioms Green92ConfidenceConversion.forty_blocks
end Green92ConfidenceConversion
