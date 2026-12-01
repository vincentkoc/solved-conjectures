import HosoyaPrimitivePairEulerProduct

/-! Rational enclosures for the two-generator Euler product, with an elementary telescoping tail. -/
namespace Arxiv.«2211.10788».SimultaneousPrimitive
open Finset Filter Topology
open scoped Classical
noncomputable section

def stepWeight (k : ℕ) : ℝ := if k.Prime ∧ Odd k then 1-loss k else 1

theorem range_partial (m : ℕ) : partialProduct m=(3871/15457:ℝ)*∏ k∈range (m+1),stepWeight k := by
  unfold partialProduct
  congr 1
  let f (x : ℕ) := if Odd x then 1-loss x else 1
  have filtered : (∏ q∈primeBank m,(1-loss q.val))=∏ q∈m.primesLE.subtype Nat.Prime,f q.val := by
    unfold primeBank
    exact prod_filter _ _
  rw [filtered,prod_subtype_eq_prod_filter f, Nat.primesLE_eq_filter_range]
  simp only [filter_filter,and_self]
  rw [prod_filter]
  apply prod_congr rfl
  intro k _
  by_cases prime : k.Prime <;> by_cases odd : Odd k <;> simp [f,stepWeight,prime,odd]

theorem partial_step (m : ℕ) : partialProduct (m+1)=partialProduct m*stepWeight (m+1) := by
  rw [range_partial,range_partial,prod_range_succ,mul_assoc]

theorem partial_nonneg (m : ℕ) : 0 ≤ partialProduct m := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 3871/15457)
  exact prod_nonneg (fun q _ => sub_nonneg.mpr (loss_bounds q.property.two_le).2)

theorem step_bounds {k : ℕ} (large : 3 ≤ k) :
    (((k:ℝ)-2)*(k+1))/(((k:ℝ)-1)*k) ≤ stepWeight k ∧ stepWeight k ≤ 1 := by
  have hk : (3:ℝ) ≤ k := by exact_mod_cast large
  have den : 0<((k:ℝ)-1)*k := by apply mul_pos <;> linarith
  unfold stepWeight
  split_ifs with pr
  · have loss_le : loss k ≤ 2/(((k:ℝ)-1)*k) := by
      unfold loss
      rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos (by linarith)) (by linarith)) den]
      nlinarith [mul_nonneg (sub_nonneg.mpr (show (1:ℝ) ≤ k by linarith)) (show (0:ℝ) ≤ k by linarith)]
    refine ⟨le_trans ?_ (sub_le_sub_left loss_le 1),sub_le_self _ (loss_bounds pr.1.two_le).1⟩
    rw [le_sub_iff_add_le,←add_div,div_le_one den]
    ring_nf <;> rfl
  · refine ⟨(div_le_one den).mpr ?_,le_rfl⟩
    nlinarith

theorem telescoping_lower {m : ℕ} (large : 61 ≤ m) :
    partialProduct 61*60/62*(((m:ℝ)+1)/(m-1)) ≤ partialProduct m := by
  induction m,large using Nat.le_induction with
  | base => norm_num <;> linarith
  | succ m hm ih =>
    have x : (61:ℝ) ≤ m := by exact_mod_cast hm
    have step := (step_bounds (k:=m+1) (by omega)).1
    push_cast at step ⊢
    have pos : 0 ≤ (((m:ℝ)+1-2)*(m+1+1))/((m+1-1)*(m+1)) := by
      apply div_nonneg <;> apply mul_nonneg <;> linarith
    rw [partial_step m]
    have h := mul_le_mul ih step pos (partial_nonneg m)
    apply le_trans (le_of_eq ?_) h
    field_simp [show (m:ℝ)-1≠0 by linarith,show (m:ℝ)+1≠0 by linarith,show (m:ℝ)≠0 by linarith] <;> ring

theorem partial_upper {m : ℕ} (large : 61 ≤ m) : partialProduct m ≤ partialProduct 61 := by
  induction m,large using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [partial_step m]
    exact (mul_le_of_le_one_right (partial_nonneg _) (step_bounds (by omega : 3 ≤ m+1)).2).trans ih

theorem certified_prefix : (1/7:ℝ)<partialProduct 61*60/62 ∧ partialProduct 61<3/20 := by
  rw [range_partial]
  norm_num [prod_range_succ,stepWeight,loss,Nat.odd_iff]

theorem density_bounds : (1/7:ℝ)<primitiveDensity ∧ primitiveDensity<3/20 := by
  obtain ⟨lo,hi⟩ := certified_prefix
  refine ⟨lo.trans_le (ge_of_tendsto partial_converges ?_),lt_of_le_of_lt (le_of_tendsto partial_converges ?_) hi⟩
  · filter_upwards [eventually_ge_atTop 61] with m hm
    have x : (61:ℝ) ≤ m := by exact_mod_cast hm
    have ratio : 1 ≤ ((m:ℝ)+1)/(m-1) := (one_le_div (by linarith)).mpr (by linarith)
    exact (le_mul_of_one_le_right (by linarith : 0 ≤ partialProduct 61*60/62) ratio).trans (telescoping_lower hm)
  · exact (eventually_ge_atTop 61).mono (fun _ h => partial_upper h)

#print axioms telescoping_lower
#print axioms certified_prefix
#print axioms density_bounds
end
end Arxiv.«2211.10788».SimultaneousPrimitive
