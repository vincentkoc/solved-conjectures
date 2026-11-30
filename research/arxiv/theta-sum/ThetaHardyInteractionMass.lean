import ThetaHardyDivisorMass
import ThetaHardySubsetBudget
import ThetaHardyRowInteractions

/-! Recombine the denominator-divisibility budgets by their exact support inside a prime bank. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyInteractionMass
open ThetaHardyDivisorMass ThetaHardyRowInteractions ThetaHardySubsetBudget ThetaHardyFlipTerms

def penalty (b : ℝ) (D : Finset ℕ) := if 2≤D.card then b^D.card else 0

theorem sum_bound (S : Finset ℕ) (primes : ∀ p∈S,p.Prime) {d : ℝ} (hd : 0<d)
    {b σ : ℝ} (hb : 0≤b) (hs : 0≤σ) (sc : ∀ p∈S,scale p d≤σ)
    (small : (S.card:ℝ)*(b*σ)≤1/2) (R : Finset (ℕ×ℕ)) :
    ∑ z∈R,penalty b (mask S z)*mass d z ≤ (2*((S.card:ℝ)*(b*σ))^2)*(∑' z,mass d z) := by
  classical
  let W := ∑' z,mass d z
  have Wp : 0≤W := tsum_nonneg (positive d)
  have belongs (z : ℕ×ℕ) : mask S z∈S.powerset := mem_powerset.mpr (filter_subset ..)
  have fiber (D : Finset ℕ) (mem : D∈S.powerset) :
      ∑ z∈R.filter (fun z => mask S z=D),penalty b (mask S z)*mass d z ≤ penalty (b*σ) D*W := by
    have sub := mem_powerset.mp mem
    let T := R.filter (fun z => mask S z=D)
    have eq (z : ℕ×ℕ) (hz : z∈T) : mask S z=D := (mem_filter.mp hz).2
    have divs (z : ℕ×ℕ) (hz : z∈T) (p : ℕ) (hp : p∈D) : p∣z.2 := by
      rw [←eq z hz] at hp
      exact (mem_filter.mp hp).2
    have m := prescribed D (fun p hp => primes p (sub hp)) hd T divs
    have P : (∏ p∈D,scale p d)≤σ^D.card := by
      rw [← Finset.prod_const]
      exact prod_le_prod (fun p hp => (scale_pos (primes p (sub hp)) d).le) (fun p hp => sc p (sub hp))
    have e : ∑ z∈T,penalty b (mask S z)*mass d z=penalty b D*(∑ z∈T,mass d z) := by
      rw [mul_sum]; exact sum_congr rfl (fun z hz => by rw [eq z hz])
    change ∑ z∈T,_≤_
    rw [e]
    by_cases h : 2≤D.card
    · simp only [penalty,if_pos h,mul_pow]
      apply (mul_le_mul_of_nonneg_left (m.trans (mul_le_mul_of_nonneg_right P Wp)) (pow_nonneg hb _)).trans_eq
      ring
    · simp [penalty,h]
  have split := sum_fiberwise_of_maps_to (s:=R) (t:=S.powerset) (g:=mask S)
    (fun z _ => belongs z) (fun z => penalty b (mask S z)*mass d z)
  rw [←split]
  apply (sum_le_sum fiber).trans
  rw [←sum_mul]
  exact mul_le_mul_of_nonneg_right (quadratic S (mul_nonneg hb hs) small) Wp

#print axioms sum_bound
end Arxiv.«2501.03234».ThetaHardyInteractionMass
