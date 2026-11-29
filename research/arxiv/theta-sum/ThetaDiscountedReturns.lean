import ThetaReturnLaplaceLoss

/-! Arbitrarily small exponential cost per raw step after discounting the return lengths. -/
noncomputable section
open Set Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaDiscountedReturns
open ThetaInducedReturnWeights ThetaReturnTailBounds ThetaReturnLaplaceLoss

def discounted (δ rate x : ℝ) (i : ℕ) (b : Bool) (s : ℕ) := exp (-rate*((s : ℝ)+1))*(prob s i b x)^(1-δ)

private lemma perturb {r δ : ℝ} (hr : 0 < r) (hδ : 0 ≤ δ) (hd : δ ≤ 1/4) :
    r^(1-δ) ≤ r+4*δ*r^(3/4 : ℝ) := by
  have h := (convexOn_rpow_left hr).2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (3/4 : ℝ))
    (show 0 ≤ 1-4*δ by linarith) (show 0 ≤ 4*δ by linarith) (by ring)
  simp only [smul_eq_mul,rpow_one] at h
  rw [show (1-4*δ)*1+4*δ*(3/4) = 1-δ by ring] at h
  linarith only [h,mul_nonneg hδ hr.le]

private lemma table_mono {f g : ℕ → Bool → ℕ → ℝ} (h : ∀ i b s, f i b s ≤ g i b s) (L K : ℕ) :
    table L K f ≤ table L K g := sum_le_sum (fun i _ => sum_le_sum (fun b _ => sum_le_sum (fun s _ => h i b s)))

private lemma extend {L K L' K' : ℕ} {f : ℕ → Bool → ℕ → ℝ} (hf : ∀ i b s, 0 ≤ f i b s)
    (hl : L ≤ L') (hk : K ≤ K') : table L K f ≤ table L' K' f := by
  unfold table
  apply (sum_le_sum (fun i _ => sum_le_sum (fun b _ =>
    sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun s _ _ => hf i b s)))).trans
  exact sum_le_sum_of_subset_of_nonneg (range_mono hk) (fun i _ _ => sum_nonneg (fun b _ => sum_nonneg (fun s _ => hf i b s)))

private theorem full {ε δ : ℝ} {M L K : ℕ} {x : ℝ} (hε : 0 < ε) (hd : 0 < δ) (ht : δ ≤ 1/4)
    (hs : (ε*δ)*(M : ℝ) ≤ 1) (hb : 4*δ*bound ≤ (ε*δ/36)*(∑ s ∈ range M, 1/((s : ℝ)+1)))
    (hL : M ≤ L) (hK : 0 < K) (hx : x ∈ Icc (0 : ℝ) 1) :
    table L K (discounted δ (ε*δ) x) ≤ 1 := by
  let rate := ε*δ
  have hrate : 0 ≤ rate := (mul_pos hε hd).le
  have pointwise (i : ℕ) (b : Bool) (s : ℕ) :
      discounted δ rate x i b s + loss rate x i b s ≤ prob s i b x + (4*δ)*(prob s i b x)^(3/4 : ℝ) := by
    let z := exp (-rate*((s : ℝ)+1))
    have hz : z ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hrate) (by positivity))
    have h := mul_le_mul_of_nonneg_left (perturb (prob_pos s i b hx) hd.le ht) (show 0 ≤ z from (exp_pos _).le)
    have hp := mul_le_mul_of_nonneg_right hz (show 0 ≤ (4*δ)*(prob s i b x)^(3/4 : ℝ) by positivity [prob_pos s i b hx])
    change z*(prob s i b x)^(1-δ)+(1-z)*prob s i b x ≤ _
    change z*(prob s i b x)^(1-δ) ≤ z*(prob s i b x+4*δ*(prob s i b x)^(3/4 : ℝ)) at h
    linarith only [h,hp]
  have ha := table_mono pointwise L K
  have hbase := substochastic L K hx
  have hcost := mul_le_mul_of_nonneg_left (ThetaReturnTailBounds.moment L K hx) (show 0 ≤ 4*δ by positivity)
  have hloss := (truncated hrate hs hL hK hx)
  change 4*δ*bound ≤ rate/36*(_) at hb
  change table L K (discounted δ rate x) ≤ 1
  unfold table at ha hloss ⊢
  simp only [sum_add_distrib,← mul_sum] at ha
  linarith only [ha,hbase,hcost,hloss,hb]

theorem discount_of {ε δ : ℝ} {M : ℕ} (hε : 0 < ε) (hδ : 0 < δ) (ht : δ ≤ 1/4)
    (hs : (ε*δ)*(M : ℝ) ≤ 1) (hb : 4*δ*bound ≤ (ε*δ/36)*(∑ s ∈ range M, 1/((s : ℝ)+1))) :
    ∀ L K : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, table L K (discounted δ (ε*δ) x) ≤ 1 := by
  intro L K x hx
  apply (extend (f := discounted δ (ε*δ) x)
    (fun i b s => mul_nonneg (exp_pos _).le (Real.rpow_nonneg (prob_pos s i b hx).le _))
    (le_max_left L M) (le_max_left K 1)).trans
  exact full hε hδ ht hs hb (le_max_right _ _) (zero_lt_one.trans_le (le_max_right _ _)) hx

theorem discount (ε : ℝ) (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/4 ∧
    ∀ L K : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, table L K (discounted δ (ε*δ) x) ≤ 1 := by
  obtain ⟨M,δ,hδ,ht,hs,hb⟩ := choice ε hε
  exact ⟨δ,hδ,ht,discount_of hε hδ ht hs hb⟩

#print axioms discount
end Arxiv.«2501.03234».ThetaDiscountedReturns
