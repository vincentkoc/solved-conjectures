import ThetaNeutralReturnRun

/-! Finite normalized return probabilities of the induced even-CF branches. -/
noncomputable section
open Set Finset
namespace Arxiv.«2501.03234».ThetaInducedReturnWeights
open ThetaPrefixCellIntegral ThetaPrefixInterlacing ThetaUnsignedPrefixCutoff ThetaInducedPrefixDensity
open ThetaNeutralReturnRun

def digit (i : ℕ) (b : Bool) (x : ℝ) := if b then inc (i+1) x else dec i x
def target (s i : ℕ) (b : Bool) (x : ℝ) := point s (digit i b x)
def derivative (s i : ℕ) (b : Bool) (x : ℝ) := (digit i b x)^2*jac s (digit i b x)
def prob (s i : ℕ) (b : Bool) (x : ℝ) := derivative s i b x*rho (target s i b x)/rho x

lemma digit_bounds (i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    0 < digit i b x ∧ digit i b x ≤ 1/2 ∧ digit i b x ≤ ((i : ℝ)+1)⁻¹ := by
  have hi := Nat.cast_nonneg (α := ℝ) i
  cases b <;> simp only [digit,Bool.false_eq_true,if_false,if_true,inc,dec,Nat.cast_add,Nat.cast_one]
  all_goals
    refine ⟨inv_pos.mpr (by linarith [hx.1,hx.2]),?_,?_⟩
    · rw [one_div]
      apply (inv_le_inv₀ (by linarith [hx.1,hx.2]) (by norm_num)).mpr
      linarith [hx.1,hx.2]
    · apply (inv_le_inv₀ (by linarith [hx.1,hx.2]) (by positivity)).mpr
      linarith [hx.1,hx.2]

lemma digit_mem (i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : digit i b x ∈ Ico (0 : ℝ) 1 :=
  ⟨(digit_bounds i b hx).1.le,(digit_bounds i b hx).2.1.trans_lt (by norm_num)⟩

lemma target_mem (s i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : target s i b x ∈ Icc (0 : ℝ) 1 :=
  point_mem s (Ico_subset_Icc_self (digit_mem i b hx))

lemma prob_pos (s i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < prob s i b x := by
  have hpos := (digit_bounds i b hx).1
  have hd := zero_lt_one.trans_le (den_ge (s := s) (digit_mem i b hx).2.le)
  have hu := (show (0 : ℝ)<1/2 by norm_num).trans_le (rho_bounds (target_mem s i b hx)).1
  have ht := (show (0 : ℝ)<1/2 by norm_num).trans_le (rho_bounds hx).1
  unfold prob derivative jac
  positivity

lemma single (L i : ℕ) (b : Bool) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ s ∈ range L, prob s i b x) ≤ (digit i b x)^2*invariant (digit i b x)/rho x := by
  have hp := (show (0 : ℝ)<1/2 by norm_num).trans_le (rho_bounds hx).1
  let a := digit i b x
  have he (s : ℕ) : prob s i b x = (a^2/rho x)*(jac s a*rho (point s a)) := by
    unfold prob derivative target
    dsimp only [a]
    ring
  simp only [he,← mul_sum]
  exact (mul_le_mul_of_nonneg_left (entrance L (digit_mem i b hx)) (div_nonneg (sq_nonneg _) hp.le)).trans_eq (by ring)

theorem substochastic (L K : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ i ∈ range K, ∑ b : Bool, ∑ s ∈ range L, prob s i b x) ≤ 1 := by
  have hp := (show (0 : ℝ)<1/2 by norm_num).trans_le (rho_bounds hx).1
  apply (sum_le_sum (fun i _ => sum_le_sum (fun b _ => single L i b hx))).trans
  simp only [Fintype.sum_bool,digit,if_true,Bool.false_eq_true,if_false]
  have hpairs (i : ℕ) : (inc (i+1) x)^2*invariant (inc (i+1) x)/rho x +
        (dec i x)^2*invariant (dec i x)/rho x =
      (right invariant i x + left invariant (i+1) x)/rho x := by
    unfold right left weight inc dec
    ring
  simp only [hpairs,← sum_div]
  exact (div_le_one hp).mpr (nonneutral K hx)

#print axioms prob_pos
#print axioms substochastic
end Arxiv.«2501.03234».ThetaInducedReturnWeights
