import Green39WeightedSubsetAverage

/-! # Exact hit probabilities on independent binary coordinates -/

open Finset Green39WeightedSubsetAverage
open scoped Classical

namespace Green39IndependentHitting

variable {X : Type*} [DecidableEq X]

noncomputable def mark (P : Prop) : ℝ := if P then 1 else 0

theorem nonneg_mark (P : Prop) : 0 ≤ mark P := by unfold mark;split <;> norm_num

omit [DecidableEq X] in
private theorem avg_mul (p q c : ℝ) (S : Finset X) (f : Finset X → ℝ) :
    avg p q S (fun A => c*f A) = c*avg p q S f := by
  unfold avg
  rw [mul_sum]
  apply sum_congr rfl
  intro A _
  ring

private theorem total {p q : ℝ} (norm : p+q=1) (S : Finset X) :
    avg p q S (fun _ => 1)=1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S out ih => simpa [avg_insert p q out,add_comm q p,norm] using ih

theorem avoid {p q : ℝ} (norm : p+q=1) (S B : Finset X) :
    avg p q S (fun A => mark (Disjoint A B))=q^(S∩B).card := by
  induction S using Finset.induction_on with
  | empty => simp [mark]
  | insert x S out ih =>
    rw [avg_insert p q out]
    by_cases hit : x∈B
    · have miss : x∉S∩B := fun h => out (mem_inter.mp h).1
      have vanish (A : Finset X) : mark (Disjoint (insert x A) B)=0 := by simp [mark,hit]
      simp only [vanish,mul_zero,add_zero,avg_mul,ih,insert_inter_of_mem hit,card_insert_of_notMem miss,pow_succ]
      ring
    · have stable (A : Finset X) : mark (Disjoint (insert x A) B)=mark (Disjoint A B) := by simp [mark,hit]
      simpa only [stable,←add_mul,add_comm q p,norm,one_mul,insert_inter_of_notMem hit] using ih

theorem hit {p q : ℝ} (norm : p+q=1) (S B : Finset X) :
    avg p q S (fun A => mark (¬Disjoint A B))=1-q^(S∩B).card := by
  have pair : avg p q S (fun A => mark (¬Disjoint A B))+avg p q S (fun A => mark (Disjoint A B))=
      avg p q S (fun _ => 1) := by
    unfold avg
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro A _
    by_cases dis : Disjoint A B <;> simp [mark,dis]
  rw [avoid norm,total norm] at pair
  linarith

#print axioms nonneg_mark
#print axioms avoid
#print axioms hit

end Green39IndependentHitting
