import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Uniform sampling of a sparse set of labels and covariance of its readable checks. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V G : Type*} [DecidableEq V] [Fintype V] [DecidableEq G] [Fintype G] [Zero G]

def visible (D : Finset V) (h : V → G) : ℝ :=
  if ∀ v∈D, h v=0 then 1 else 0

theorem visible_mean (D : Finset V) : (𝔼 h : V → G, visible D h) = (1/(Fintype.card G : ℝ))^D.card := by
  classical
  let u (v : V) (g : G) : ℝ := if v∈D then (if g=0 then 1 else 0) else 1
  have factor (h : V → G) : visible D h=∏ v,u v (h v) := by
    change _=∏ v,if v∈D then (if h v=0 then (1:ℝ) else 0) else 1
    rw [Fintype.prod_ite_mem]
    by_cases hit : ∀ v∈D,h v=0
    · rw [visible,if_pos hit]
      exact (prod_eq_one fun i hi => if_pos (hit i hi)).symm
    · have fail : ∃ v∈D,h v≠0 := by
        by_contra! none
        exact hit none
      obtain ⟨v,hv,ne⟩ := fail
      rw [visible,if_neg hit,eq_comm]
      exact prod_eq_zero hv (if_neg ne)
  have prodmean : (∑ h : V → G, ∏ v,u v (h v))=∏ v,∑ g,u v g := by
    simpa using sum_prod_piFinset (univ : Finset G) u
  have row (v : V) : (∑ g,u v g)/(Fintype.card G : ℝ) = if v∈D then 1/(Fintype.card G : ℝ) else 1 := by
    by_cases hv : v∈D <;> simp [u,hv]
  simp_rw [factor]
  rw [Fintype.expect_eq_sum_div_card,prodmean]
  calc
    _ = ∏ v,(∑ g,u v g)/(Fintype.card G : ℝ) := by simp [prod_div_distrib]
    _ = _ := by simp_rw [row]; simp
omit [Fintype G] in
theorem visible_pair (D E : Finset V) (h : V → G) :
    visible D h*visible E h=visible (D∪E) h := by
  simp only [visible,forall_mem_union]
  split_ifs <;> simp_all

theorem visible_independent (D E : Finset V) (disj : Disjoint D E) :
    (𝔼 h : V → G,visible D h*visible E h) =
      (𝔼 h : V → G,visible D h)*(𝔼 h : V → G,visible E h) := by
  simp_rw [visible_pair]
  rw [visible_mean,visible_mean,visible_mean,card_union_of_disjoint disj,pow_add]
variable {C : Type*}

private theorem cov_bound (D E : Finset V) :
    (𝔼 h : V → G,visible D h*visible E h) -
      (𝔼 h : V → G,visible D h)*(𝔼 h : V → G,visible E h) ≤
        if Disjoint D E then 0 else 1 := by
  classical
  by_cases sep : Disjoint D E
  · rw [if_pos sep,visible_independent D E sep,sub_self]
  · rw [if_neg sep]
    simp_rw [visible_pair]
    rw [visible_mean,visible_mean,visible_mean]
    have gc : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos (α:=G)
    have p : 0 ≤ 1/(Fintype.card G : ℝ) := by positivity
    have ub : 1/(Fintype.card G : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr gc
    exact (sub_le_self _ (by positivity)).trans (pow_le_one₀ p ub)

/-- The number of pairs of intersecting supports bounds the second
central moment of the number of sampled supports. -/
theorem readable_variance (R : Finset C) (D : C → Finset V) (r : ℕ) (sz : ∀ c∈R,(D c).card=r) :
    (𝔼 h : V → G, ((∑ c ∈ R,visible (D c) h) - R.card*(1/(Fintype.card G : ℝ))^r)^2) ≤
      ∑ c ∈ R, ((R.filter fun d => ¬Disjoint (D c) (D d)).card : ℝ) := by
  classical
  let p : ℝ := (1/(Fintype.card G : ℝ))^r
  have av (c : C) (hc : c∈R) : (𝔼 h : V → G,visible (D c) h)=p := by rw [visible_mean,sz c hc]
  have centred (h : V → G) : (∑ c ∈ R,visible (D c) h)-R.card*p =
      ∑ c ∈ R,(visible (D c) h-p) := by simp [sum_sub_distrib]
  have pair (c d : C) (hc : c∈R) (hd : d∈R) :
      (𝔼 h : V → G,(visible (D c) h-p)*(visible (D d) h-p)) ≤ if Disjoint (D c) (D d) then 0 else 1 := by
    have eq (h : V → G) : (visible (D c) h-p)*(visible (D d) h-p)=
        visible (D c) h*visible (D d) h - p*visible (D c) h - p*visible (D d) h + p*p := by ring
    simp_rw [eq]
    rw [expect_add_distrib,expect_sub_distrib,expect_sub_distrib,←mul_expect,←mul_expect,av c hc,av d hd,Fintype.expect_const]
    have h := cov_bound (G:=G) (D c) (D d)
    rw [av c hc,av d hd] at h
    linarith
  change (𝔼 h : V → G, ((∑ c ∈ R,visible (D c) h)-R.card*p)^2) ≤ _
  simp_rw [centred,pow_two,sum_mul_sum,expect_sum_comm]
  apply sum_le_sum
  intro c hc
  calc
    _ ≤ ∑ d ∈ R,if Disjoint (D c) (D d) then (0:ℝ) else 1 := sum_le_sum fun d hd => pair c d hc hd
    _ = _ := by simp [card_filter,apply_ite]
#print axioms readable_variance
#print axioms visible_mean
#print axioms visible_independent
end Green33LiftRecovery
