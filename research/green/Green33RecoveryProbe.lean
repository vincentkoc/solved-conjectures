import Green33RecoverySample
import Mathlib.Algebra.Order.BigOperators.Expect

/-! A single small sample makes many local checks readable at most coordinates. -/
open Finset
open scoped BigOperators
namespace Green33LiftRecovery
variable {V C G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] [Zero G]

def zeroSet (h : V → G) := univ.filter fun a => h a=0

def seenRows (R : Finset C) (D : C → Finset V) (S : Finset V) :=
  (R.filter fun c => D c ⊆ S).card

omit [DecidableEq V] [Fintype G] in
private theorem visible_iff (D : Finset V) (h : V → G) : (∀ a∈D,h a=0) ↔ D ⊆ zeroSet h := by
  simp [zeroSet,Finset.subset_iff]

omit [Fintype G] in
private theorem seen_eq (R : Finset C) (D : C → Finset V) (h : V → G) :
    (seenRows R D (zeroSet h) : ℝ)=∑ c ∈ R, visible (D c) h := by
  simp only [seenRows,card_filter,Nat.cast_sum,visible,visible_iff,apply_ite,Nat.cast_one,Nat.cast_zero]

private theorem expected_size : (𝔼 h : V → G,((zeroSet h).card : ℝ)) =
    (Fintype.card V : ℝ)/(Fintype.card G : ℝ) := by
  have eq (h : V → G) : ((zeroSet h).card : ℝ)=∑ a : V,visible {a} h := by
    simp only [zeroSet,card_filter,Nat.cast_sum,visible,Finset.mem_singleton,forall_eq,apply_ite,Nat.cast_one,Nat.cast_zero]
  simp_rw [eq,expect_sum_comm,visible_mean,card_singleton,pow_one]
  simp [div_eq_mul_inv]

/-- A label with expected readable degree at least 2L pays L² in the
second moment whenever fewer than L checks are readable. -/
theorem exists_sample (Q : Type*) [Fintype Q] [DecidableEq Q] [Zero Q]
    (A : Finset V) (R : V → Finset C) (D : V → C → Finset V) (r : ℕ)
    (size : ∀ a∈A, ∀ c∈R a,(D a c).card=r) (L : ℝ) (pos : 0<L)
    (degree : ∀ a∈A,2*L ≤ (R a).card*(1/(Fintype.card Q : ℝ))^r) :
    ∃ S : Finset V, (S.card : ℝ)+(A.filter fun a => (seenRows (R a) (D a) S : ℝ)<L).card ≤
      (Fintype.card V : ℝ)/(Fintype.card Q : ℝ) +
      (∑ a ∈ A,∑ c ∈ R a,(((R a).filter fun d => ¬Disjoint (D a c) (D a d)).card : ℝ))/L^2 := by
  classical
  let low (a : V) (h : V → Q) : ℝ := if (seenRows (R a) (D a) (zeroSet h) : ℝ)<L then 1 else 0
  have per (a : V) (ha : a∈A) : (𝔼 h,low a h) ≤
      (∑ c ∈ R a,(((R a).filter fun d => ¬Disjoint (D a c) (D a d)).card : ℝ))/L^2 := by
    apply (le_div_iff₀ (sq_pos_of_pos pos)).mpr
    rw [mul_comm, mul_expect]
    apply (expect_le_expect _).trans (readable_variance (G:=Q) (R a) (D a) r (size a ha))
    intro h _
    rw [←seen_eq]
    change L^2*(if _ then 1 else 0) ≤ _
    split_ifs with b
    · have big := degree a ha
      rw [mul_one]
      nlinarith [sq_nonneg ((R a).card*(1/(Fintype.card Q : ℝ))^r-(seenRows (R a) (D a) (zeroSet h) : ℝ)-L)]
    · rw [mul_zero]; positivity
  have h := sum_le_sum per
  rw [←expect_sum_comm,←sum_div] at h
  have obj := add_le_add (le_of_eq (expected_size (V:=V) (G:=Q))) h
  rw [←expect_add_distrib] at obj
  obtain ⟨h,_,bound⟩ := exists_le_of_expect_le univ_nonempty obj
  refine ⟨zeroSet h,?_⟩
  simpa only [low,card_filter,Nat.cast_sum,apply_ite,Nat.cast_one,Nat.cast_zero] using bound
#print axioms exists_sample
end Green33LiftRecovery
