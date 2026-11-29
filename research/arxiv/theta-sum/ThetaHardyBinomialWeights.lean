import ThetaHardyMellinRate

/-! The signed extrapolation from the first k Mellin samples has multiplier 1−(1−n⁻ᵈ)ᵏ. -/
noncomputable section
open Filter Finset Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBinomialWeights
open ThetaHardyEndpointWeights ThetaHardyEndpointBlocks

def coefficient (k j : ℕ) : ℝ := -((-1:ℝ)^(j+1)*(k.choose (j+1):ℝ))
def degree (d : ℝ) (j : ℕ) := (j+1:ℕ)*d
def loss (d : ℝ) (n : ℕ) := 1-multiplier d n
def weight (k : ℕ) (d : ℝ) (n : ℕ) := 1-(loss d n)^k
def step (k : ℕ) (d : ℝ) (n : ℕ) := weight k d n-weight k d (n+1)

lemma degree_pos {d : ℝ} (hd : 0<d) (j : ℕ) : 0<degree d j := by unfold degree;positivity

lemma power (d : ℝ) (j n : ℕ) : multiplier (degree d j) n=(multiplier d n)^(j+1) := by
  rw [degree,multiplier,multiplier,mul_comm (↑(j+1):ℝ) d,Real.rpow_mul (by positivity),Real.rpow_natCast]

lemma expansion (k : ℕ) (d : ℝ) (n : ℕ) :
    ∑ j∈range k,coefficient k j*multiplier (degree d j) n=weight k d n := by
  let w := multiplier d n
  have h := add_pow (-w) (1:ℝ) k
  rw [sum_range_succ'] at h
  simp only [one_pow,mul_one,pow_zero,Nat.choose_zero_right,Nat.cast_one] at h
  simp only [power,coefficient,neg_mul,sum_neg_distrib]
  have e : (∑ j∈range k,((-1:ℝ)^(j+1)*(k.choose (j+1):ℝ))*w^(j+1))=
      ∑ j∈range k,(-w)^(j+1)*(k.choose (j+1):ℝ) := by
    apply sum_congr rfl
    intro j _
    rw [show -w=(-1:ℝ)*w by ring,mul_pow]
    ring
  change -(∑ j∈range k,((-1:ℝ)^(j+1)*(k.choose (j+1):ℝ))*w^(j+1))=1-(1-w)^k
  rw [e,show 1-w= -w+1 by ring,h]
  ring

lemma loss_bounds {d : ℝ} (hd : 0≤d) {n : ℕ} (hn : 0<n) : 0≤loss d n ∧ loss d n≤1 := by
  refine ⟨sub_nonneg.mpr (bound hd hn),sub_le_self _ ?_⟩
  unfold multiplier;positivity

lemma bounded {d : ℝ} (hd : 0≤d) {n : ℕ} (hn : 0<n) (k : ℕ) : 0≤weight k d n ∧ weight k d n≤1 := by
  have b := loss_bounds hd hn
  exact ⟨sub_nonneg.mpr (pow_le_one₀ b.1 b.2),sub_le_self _ (pow_nonneg b.1 _)⟩

lemma step_nonneg {d : ℝ} (hd : 0≤d) {n : ℕ} (hn : 0<n) (k : ℕ) : 0 ≤ step k d n := by
  have m := dec_nn hd hn
  have l : loss d n≤loss d (n+1) := by unfold loss;unfold decrement at m;linarith
  have p := pow_le_pow_left₀ (loss_bounds hd hn).1 l k
  unfold step weight;linarith

lemma log_bound (d : ℝ) {n : ℕ} (hn : 0<n) : loss d n≤d*log (n:ℝ) := by
  have h : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  have E := Real.add_one_le_exp (-(log (n:ℝ)*d))
  rw [loss,multiplier,one_div,rpow_def_of_pos (inv_pos.mpr h),log_inv,neg_mul]
  linarith only [E]

#print axioms expansion
#print axioms step_nonneg
end Arxiv.«2501.03234».ThetaHardyBinomialWeights
