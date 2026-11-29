import Erdos478LargeAnchorScores

/-! # A valuation bound for an arbitrary chosen set of exceptional primes -/
namespace Erdos478.LogFarey
open Finset Real AnchorQuotients
open scoped Classical
noncomputable section

/-- The cutoffs and precision may vary on the chosen set. Only their envelopes on
that set enter the bound. -/
theorem bounded_prime_slice (S : Finset ℕ) {Q H : ℕ → ℕ} {D : ℕ → ℝ} {q h : ℕ} {Y e : ℝ}
    (qpos : 0<q) (hpos : 0<h) (Ypos : 0<Y) (en : 0≤e)
    (cap : ∀ p∈S,p.Prime ∧ Y≤p ∧ Q p≤q ∧ H p≤h ∧ D p≤e ∧
      1≤D p*weightedScore 1 0 p (Q p) (H p)) :
    (S.card:ℝ)*log Y≤e*spanCost q h := by
  have point (p : ℕ) (hp : p∈S) : log Y≤e*(weightedScore 1 0 p q h*log p) := by
    obtain ⟨pr,hi,cq,ch,ed,threshold⟩ := cap p hp
    have nz : 0≤weightedScore 1 0 p (Q p) (H p) := sum_nonneg (fun z _ => pairWeight_nonneg p z)
    have one := threshold.trans (mul_le_mul ed (weightedScore_mono cq ch) nz en)
    have lp := log_nonneg (Nat.one_le_cast.mpr pr.one_le)
    exact (log_le_log Ypos hi).trans (by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right one lp)
  calc (S.card:ℝ)*log Y=∑ _p∈S,log Y := by simp
       _≤_ := (sum_le_sum point).trans (by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (weighted_budget S qpos hpos) en)

#print axioms bounded_prime_slice
end
end Erdos478.LogFarey
