import ThetaHardyBinomialBlocks

/-! Splitting the extrapolation order leaves two telescoping positive families of increments. -/
noncomputable section
open Finset Real
namespace Arxiv.«2501.03234».ThetaHardyLatticeIncrements
open ThetaHardyBinomialWeights ThetaHardyBinomialBlocks ThetaHardyEndpointBlocks

lemma step_eq (k : ℕ) (d : ℝ) (n : ℕ) : step k d n=(loss d (n+1))^k-(loss d n)^k := by
  unfold step weight;ring

lemma product_step {u v : ℝ} (hu : 0≤u) (h : u≤v) (hv : v≤1) {m t : ℕ} (ht : m≤t) :
    v^(m+t)-u^(m+t)≤v^m*((v^m-u^m)+(v^t-u^t)) := by
  have h₁ := pow_le_pow_left₀ hu h m
  have h₂ := pow_le_pow_left₀ hu h t
  have h₃ := pow_le_pow_of_le_one (hu.trans h) hv ht
  have a := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr h₁)
  have b := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr h₂)
  rw [pow_add,pow_add]
  linarith only [a,b]

theorem split {d : ℝ} (hd : 0≤d) {n m t : ℕ} (hn : 0<n) (ht : m≤t) :
    step (m+t) d n≤loss d (n+1)^m*(step m d n+step t d n) := by
  have m₁ := dec_nn hd hn
  have le : loss d n≤loss d (n+1) := by unfold loss; unfold decrement at m₁;linarith
  simp only [step_eq]
  exact product_step (loss_bounds hd hn).1 le (loss_bounds hd (Nat.succ_pos n)).2 ht

theorem total {d : ℝ} (hd : 0≤d) (k : ℕ) {N : ℕ} (hN : 1≤N) :
    ∑ n∈Ico 1 N,step k d n≤1 := by
  rw [telescopes k d hN]
  exact (sub_le_self _ (bounded hd (by omega : 0<N) k).1).trans (bounded hd (by decide : 0<1) k).2

#print axioms split
#print axioms total
end Arxiv.«2501.03234».ThetaHardyLatticeIncrements
