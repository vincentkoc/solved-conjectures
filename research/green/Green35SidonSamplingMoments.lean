import Green35SidonSamplingLaw

/-! Exponential moments of occupied disjoint groups in a finite Bernoulli sample. -/
namespace Green35SidonRounding
open Finset

variable {α β : Type*} [DecidableEq α]

def groupCount (E : Finset β) (t : β → Finset α) (S : Finset α) : ℕ :=
  (E.filter (fun e => t e ⊆ S)).card

theorem expect_mono {U : Finset α} {p : α → ℝ} (hp : ∀ i∈U, p i ∈ Set.Icc 0 1)
    {f g : Finset α → ℝ} (le : ∀ S ⊆ U, f S ≤ g S) : expect U p f ≤ expect U p g := by
  apply sum_le_sum;intro S hs
  have h := mem_powerset.mp hs
  exact mul_le_mul_of_nonneg_left (le S h) (weight_nonneg h hp)

theorem expect_add (U : Finset α) (p : α → ℝ) (f g : Finset α → ℝ) :
    expect U p (fun S => f S+g S) = expect U p f+expect U p g := by
  simp only [expect,mul_add,sum_add_distrib]

/-- For every real tilt, the exponential moment is bounded by the moment of a
Poisson variable with the same mean. -/
theorem matching_mgf (U : Finset α) (p : α → ℝ) (hp : ∀ i∈U, p i ∈ Set.Icc 0 1)
    (E : Finset β) (t : β → Finset α) (sub : ∀ e∈E, t e ⊆ U)
    (disj : (E : Set β).PairwiseDisjoint t) (v b : ℝ) :
    expect U p (fun S => Real.exp (v*(groupCount E t S:ℝ)+b)) ≤
      Real.exp ((Real.exp v-1)*(∑ e ∈ E, ∏ i ∈ t e, p i)+b) := by
  classical
  let m (e : β) := ∏ i ∈ t e, p i
  have factor (S : Finset α) :
      Real.exp (v*(groupCount E t S:ℝ)+b) =
        Real.exp b * ∏ e ∈ E, (1+(Real.exp v-1)*marked (t e) S) := by
    have cnt : (groupCount E t S:ℝ) = ∑ e ∈ E, marked (t e) S := by
      simp only [marked,sum_boole,groupCount]
    rw [cnt,mul_sum,Real.exp_add,Real.exp_sum,mul_comm]
    congr 1
    apply prod_congr rfl;intro e _
    by_cases he : t e ⊆ S <;> simp [marked,he]
  simp_rw [factor]
  rw [expect_const_mul,matching_product _ _ _ _ sub disj,Real.exp_add,mul_comm _ (Real.exp b)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos b).le
  simp only [mul_sum,Real.exp_sum]
  apply prod_le_prod
  · intro e he
    have h0 : 0 ≤ m e := prod_nonneg fun i hi => (hp i (sub e he hi)).1
    have h1 : m e≤1 := prod_le_one (fun i hi => (hp i (sub e he hi)).1)
      (fun i hi => (hp i (sub e he hi)).2)
    change 0 ≤ 1+(Real.exp v-1)*m e
    nlinarith only [mul_nonneg (Real.exp_pos v).le h0,h1]
  · intro e _
    simpa only [add_comm] using Real.add_one_le_exp ((Real.exp v-1)*m e)

/-- If a potential has expectation below one, some subset has potential below one. -/
theorem exists_potential_lt_one {U : Finset α} {p : α → ℝ} (hp : ∀ i∈U, p i ∈ Set.Icc 0 1)
    (f : Finset α → ℝ) (small : expect U p f < 1) : ∃ S ⊆ U, f S < 1 := by
  by_contra! fail
  have lo := expect_mono hp (f:=fun _ => 1) (g:=f) fail
  rw [expect_one] at lo
  linarith

#print axioms groupCount
#print axioms expect_mono
#print axioms expect_add
#print axioms matching_mgf
#print axioms exists_potential_lt_one
end Green35SidonRounding
