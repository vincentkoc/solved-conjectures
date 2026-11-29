import ThetaReturnTailBounds

/-! A finite Laplace penalty for the long neutral runs. -/
noncomputable section
open Set Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaReturnLaplaceLoss
open ThetaInducedReturnWeights ThetaReturnTailBounds

def table (L K : ℕ) (f : ℕ → Bool → ℕ → ℝ) := ∑ i ∈ range K, ∑ b : Bool, ∑ s ∈ range L, f i b s
def loss (rate : ℝ) (x : ℝ) (i : ℕ) (b : Bool) (s : ℕ) := (1-exp (-rate*((s : ℝ)+1)))*prob s i b x

lemma loss_nonneg {rate x : ℝ} (hrate : 0 ≤ rate) (hx : x ∈ Icc (0 : ℝ) 1) (i : ℕ) (b : Bool) (s : ℕ) :
    0 ≤ loss rate x i b s :=
  mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (by positivity))))
    (prob_pos s i b hx).le

lemma penalty {u : ℝ} (hu : 0 ≤ u) (hs : u ≤ 1) : u/2 ≤ 1-exp (-u) := by
  have hp := exp_pos u
  have h := Real.add_one_le_exp u
  have h₁ : (exp u)⁻¹ ≤ (1+u)⁻¹ := (inv_le_inv₀ hp (by linarith)).mpr (by linarith)
  have h₂ : u/2 ≤ 1-(1+u)⁻¹ := by
    have he : 1-(1+u)⁻¹ = u/(1+u) := by field_simp; ring
    rw [he,le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg hu (sub_nonneg.mpr hs)]
  rw [exp_neg]
  linarith

lemma truncated {M L K : ℕ} {rate x : ℝ} (hrate : 0 ≤ rate) (hM : rate*(M : ℝ) ≤ 1)
    (hL : M ≤ L) (hK : 0 < K) (hx : x ∈ Icc (0 : ℝ) 1) :
    (rate/36)*(∑ s ∈ range M, 1/((s : ℝ)+1)) ≤ table L K (loss rate x) := by
  have low (s : ℕ) (hs : s ∈ range M) : (rate/36)*(1/((s : ℝ)+1)) ≤ loss rate x 0 false s := by
    have hn : (s : ℝ)+1 ≤ M := by exact_mod_cast (mem_range.mp hs)
    have hpos : 0 ≤ rate*((s : ℝ)+1) := mul_nonneg hrate (by positivity)
    have hh := penalty hpos ((mul_le_mul_of_nonneg_left hn hrate).trans hM)
    rw [← neg_mul] at hh
    unfold loss
    apply (show rate/36*(1/((s : ℝ)+1)) = rate*((s : ℝ)+1)/2 * (1/(18*((s : ℝ)+1)^2)) by field_simp; ring).le.trans
    exact mul_le_mul hh (lower s hx) (by positivity) (by linarith only [hh,hpos])
  rw [mul_sum]
  apply (sum_le_sum low).trans
  have hn := loss_nonneg hrate hx
  have h₁ : (∑ s ∈ range M, loss rate x 0 false s) ≤ ∑ s ∈ range L, loss rate x 0 false s :=
    sum_le_sum_of_subset_of_nonneg (range_mono hL) (fun i _ _ => hn _ _ i)
  have h₂ : (∑ s ∈ range L, loss rate x 0 false s) ≤ ∑ b : Bool, ∑ s ∈ range L, loss rate x 0 b s :=
    single_le_sum (fun b _ => sum_nonneg (fun s _ => hn 0 b s)) (mem_univ false)
  exact h₁.trans (h₂.trans (single_le_sum (fun i _ => sum_nonneg (fun b _ => sum_nonneg (fun s _ => hn i b s))) (mem_range.mpr hK)))

lemma choice (ε : ℝ) (hε : 0 < ε) : ∃ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
    (ε*δ)*(M : ℝ) ≤ 1 ∧ 4*δ*bound ≤ (ε*δ/36)*(∑ s ∈ range M, 1/((s : ℝ)+1)) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp (Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_ge_atTop (144*bound/ε))
  have h := (div_le_iff₀ hε).mp (hM M le_rfl)
  let δ := min (1/4 : ℝ) (1/(ε*((M : ℝ)+1)))
  have hp : 0 < δ := lt_min (by norm_num) (by positivity)
  refine ⟨M,δ,hp,min_le_left _ _,?_,?_⟩
  · have ht := (le_div_iff₀ (mul_pos hε (by positivity : 0 < (M : ℝ)+1))).mp (min_le_right (1/4 : ℝ) (1/(ε*((M : ℝ)+1))))
    change ε*δ*M ≤ 1
    change δ*(ε*((M : ℝ)+1)) ≤ 1 at ht
    nlinarith only [ht,mul_pos hε hp]
  · have ht := mul_le_mul_of_nonneg_right h hp.le
    linarith only [ht]

#print axioms truncated
#print axioms choice
end Arxiv.«2501.03234».ThetaReturnLaplaceLoss
