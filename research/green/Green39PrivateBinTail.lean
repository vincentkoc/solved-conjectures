import Green39ContainedSampleRooting

/-! # Lower tails for the count of witnessed bins -/

open Finset Green39IndependentHitting
open scoped Classical

namespace Green39PrivateBinTail

variable {I X : Type*} [DecidableEq I]

omit [DecidableEq I] in
theorem subsets (V : Finset I) (x : ℝ) :
    (∑ D ∈ V.powerset, x^D.card) = (1+x)^V.card := by
  simpa using (prod_one_add (f:=fun _ : I => x) V).symm

theorem variable_subsets (V : Finset I) (P : I → Prop) (x : ℝ) :
    (∑ D ∈ V.powerset, x^D.card * mark (∀ i∈D, ¬P i)) =
      (1+x)^(V.filter fun i => ¬P i).card := by
  classical
  let U := V.filter fun i => ¬P i
  have eq : V.powerset.filter (fun D => ∀ i∈D, ¬P i) = U.powerset := by
    ext D
    simp only [mem_filter,mem_powerset]
    exact ⟨fun ⟨sub,no⟩ i hi => mem_filter.mpr ⟨sub hi,no i hi⟩,
      fun sub => ⟨fun i hi => (mem_filter.mp (sub hi)).1,fun i hi => (mem_filter.mp (sub hi)).2⟩⟩
  rw [←subsets U,←eq,sum_filter]
  apply sum_congr rfl
  intro D _
  by_cases ok : ∀ i∈D, ¬P i <;> simp [mark,ok]

theorem sum_bound (W : Finset X) (V : Finset I) (P : I → X → Prop) {x τ : ℝ} (nn : 0 ≤ x)
    (bounds : ∀ D ⊆ V, (∑ f∈W, mark (∀ i∈D, ¬P i f)) ≤ W.card*τ^D.card) :
    (∑ f∈W, (1+x)^(V.filter (fun i => ¬P i f)).card) ≤ W.card*(1+x*τ)^V.card := by
  classical
  simp_rw [←variable_subsets, sum_comm (s:=W) (t:=V.powerset)]
  calc
    _ = ∑ D ∈ V.powerset, x^D.card * ∑ f∈W,mark (∀ i∈D, ¬P i f) := by simp_rw [mul_sum]
    _ ≤ ∑ D ∈ V.powerset, x^D.card*(W.card*τ^D.card) := sum_le_sum fun D h =>
      mul_le_mul_of_nonneg_left (bounds D (mem_powerset.mp h)) (pow_nonneg nn _)
    _ = _ := by
      rw [←subsets V,mul_sum]
      apply sum_congr rfl
      intro D _
      rw [mul_pow]
      ring

/-- The finite exponential-moment bound covers arbitrary dependence among the bins.
Only the probabilities that prescribed sets of bins all lack a witness enter. -/
theorem tail (W : Finset X) (V : Finset I) (P : I → X → Prop) (B : ℕ) {x τ : ℝ}
    (nn : 0 ≤ x) (pop : 0 < W.card)
    (bounds : ∀ D ⊆ V, (∑ f∈W, mark (∀ i∈D, ¬P i f)) ≤ W.card*τ^D.card) :
    (((W.filter (fun f => (V.filter fun i => P i f).card ≤ B)).card:ℝ)/W.card) ≤
      (1+x)^B*((1+x*τ)/(1+x))^V.card := by
  classical
  have one : 1 ≤ 1+x := by linarith
  have plus : 0 < 1+x := by linarith
  let E := fun f => (V.filter fun i => P i f).card ≤ B
  have point (f) : (1+x)^V.card * mark (E f) ≤ (1+x)^B*(1+x)^(V.filter fun i => ¬P i f).card := by
    by_cases yes : E f
    · rw [mark,if_pos yes,mul_one,←pow_add]
      apply pow_le_pow_right₀ one
      have id := V.card_filter_add_card_filter_not (fun i => P i f)
      dsimp [E] at yes
      omega
    · rw [mark,if_neg yes,mul_zero]
      positivity
  have h := sum_le_sum (s:=W) (fun f _ => point f)
  rw [←mul_sum,←mul_sum] at h
  have count : (∑ f ∈ W,mark (E f)) = ((W.filter E).card:ℝ) := by
    simp [mark,sum_boole]
    congr 1
    ext f
    simp
  rw [count] at h
  have cmp := h.trans (mul_le_mul_of_nonneg_left (sum_bound W V P nn bounds) (pow_nonneg plus.le B))
  change ((W.filter E).card:ℝ)/W.card ≤ _
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (by exact_mod_cast pop) (pow_pos plus _)]
  linarith only [cmp]

#print axioms sum_bound
#print axioms tail

end Green39PrivateBinTail
