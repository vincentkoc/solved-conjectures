import ThetaPrefixEndpointMoment
import ThetaReturnResolvent
import ThetaDiscountedReturns

/-! Transfer of the induced discount to every raw inverse-digit alphabet. -/
noncomputable section
open Set Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaRawReturnEnvelope
open ThetaPrefixEndpointMoment ThetaPrefixDigitCells ThetaPrefixCellIntegral ThetaInducedReturnWeights
open ThetaDiscountedReturns ThetaReturnLaplaceLoss ThetaReturnResolvent ThetaInducedPrefixDensity

def branchCost (a : ℝ) (f : ℝ → ℝ) (x : ℝ) (i : ℕ) (b : Bool) :=
  ((digit i b x)^2)^a*f (digit i b x)

lemma split_raw (K : ℕ) (a : ℝ) (f : ℝ → ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hf : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ f y) :
    raw K a f x ≤ ((inc 0 x)^2)^a*f (inc 0 x)+(∑ i ∈ range K, ∑ b : Bool, branchCost a f x i b) := by
  let u (i : ℕ) := ((inc i x)^2)^a*f (inc i x)
  let v (i : ℕ) := ((dec i x)^2)^a*f (dec i x)
  have hu (i : ℕ) : 0 ≤ u i := mul_nonneg (Real.rpow_nonneg (sq_nonneg _) _) (hf _ (inc_mem _ hx))
  have h := sum_range_succ' u K
  rw [sum_range_succ] at h
  unfold raw
  change (∑ w : Fin K × Bool, _) ≤ _
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,point,branchCost,digit,Bool.false_eq_true,if_false,if_true]
  change (∑ i : Fin K, (u i+v i)) ≤ u 0+∑ i ∈ range K, (u (i+1)+v i)
  rw [sum_add_distrib,Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range,sum_add_distrib]
  linarith only [h,hu K]

private lemma return_sum (a rate z : ℝ) (hz : z = exp (-rate)) (L K : ℕ) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (δ : ℝ) (ha : a = 1-δ) :
    z*(∑ i ∈ range K, ∑ b : Bool, branchCost a (envelope a z L) x i b) =
      (rho x)^a*table (L+1) K (discounted δ rate x) := by
  unfold table
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro b _
  unfold branchCost envelope
  rw [mul_sum,mul_sum,mul_sum]
  apply sum_congr rfl
  intro s _
  have hz' : z^(s+1) = exp (-rate*((s : ℝ)+1)) := by
    rw [hz,← exp_nat_mul]
    congr 1
    push_cast
    ring
  have hr := return_step hx a s i b
  unfold discounted
  rw [← hz',pow_succ z s,← ha]
  calc
    _ = (z^s*z)*(((digit i b x)^2)^a*shell a s (digit i b x)) := by ac_rfl
    _ = _ := by rw [hr]; ac_rfl

theorem dominates {ε δ : ℝ} (_hε : 0 < ε) (hd : 0 < δ) (ht : δ ≤ 1/4)
    (h : ∀ L K : ℕ, ∀ x ∈ Icc (0 : ℝ) 1, table L K (discounted δ (ε*δ) x) ≤ 1)
    (t K : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    exp (-(ε*δ))*raw K (1-δ) (envelope (1-δ) (exp (-(ε*δ))) t) x ≤
      envelope (1-δ) (exp (-(ε*δ))) (t+1) x := by
  let a := 1-δ
  let z := exp (-(ε*δ))
  let E := envelope a z t
  have hz : 0 < z := exp_pos _
  have ha : 0 ≤ a := by dsimp [a]; linarith
  have hE (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ E y :=
    sum_nonneg (fun s _ => mul_nonneg (pow_nonneg hz.le _) (shell_bounds ha hy s).1)
  have hr := mul_le_mul_of_nonneg_left (split_raw K a E hx hE) hz.le
  have hne := neutral_step hx a z t
  have hret := return_sum a (ε*δ) z rfl t K hx δ rfl
  have hsum := mul_le_mul_of_nonneg_left (h (t+1) K x hx) (Real.rpow_nonneg (by linarith only [(rho_bounds hx).1] : 0 ≤ rho x) a)
  change z*raw K a E x ≤ envelope a z (t+1) x
  change z*((inc 0 x)^2)^a*E (inc 0 x) = _ at hne
  change z*(∑ i ∈ range K, ∑ b : Bool, branchCost a E x i b) = _ at hret
  linarith only [hr,hne,hret,hsum]

#print axioms dominates
end Arxiv.«2501.03234».ThetaRawReturnEnvelope
