import Green39IndependentHitting

/-! # Exact Bernoulli probability of hitting disjoint cells -/

open Finset Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical

namespace Green39DisjointHitLaw

variable {G ι : Type*} [Fintype G]

theorem factor {p q : ℝ} (norm : p+q=1) (B : ι → Finset G)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (I : Finset ι) (U : Finset G)
    (away : ∀ i∈I, Disjoint U (B i)) :
    avg p q univ (fun A : Finset G => mark (Disjoint A U ∧ ∀ i∈I, ¬Disjoint A (B i))) =
      q^U.card*∏ i∈I, (1-q^(B i).card) := by
  classical
  induction I using Finset.induction_on generalizing U with
  | empty => simpa using avoid norm (univ : Finset G) U
  | @insert j I out ih =>
    let hit := fun (A : Finset G) => ∀ i∈I, ¬Disjoint A (B i)
    have sep : Disjoint U (B j) := away j (mem_insert_self ..)
    have rest : ∀ i∈I, Disjoint U (B i) := fun i hi => away i (mem_insert_of_mem hi)
    have both : ∀ i∈I, Disjoint (U∪B j) (B i) := by
      intro i hi
      exact disjoint_union_left.mpr ⟨rest i hi,apart (fun e => out (e ▸ hi))⟩
    have eq (A : Finset G) : mark (Disjoint A U ∧ ∀ i∈insert j I, ¬Disjoint A (B i)) =
        mark (Disjoint A U ∧ hit A)-mark (Disjoint A (U∪B j) ∧ hit A) := by
      by_cases h : Disjoint A U <;> by_cases b : Disjoint A (B j) <;> by_cases r : hit A <;>
        simp [mark,disjoint_union_right,h,b,hit] at r ⊢
    simp_rw [eq]
    have delta (f g : Finset G → ℝ) : avg p q univ (fun A => f A-g A) = avg p q univ f-avg p q univ g := by
      unfold avg
      simp only [mul_sub,sum_sub_distrib]
    rw [delta,ih U rest,ih (U∪B j) both,card_union_of_disjoint sep,pow_add,prod_insert out]
    ring

theorem uniform {p q : ℝ} (norm : p+q=1) (B : ι → Finset G)
    (apart : Pairwise fun i j => Disjoint (B i) (B j)) (I : Finset ι) {m : ℕ} (sizes : ∀ i∈I, (B i).card=m) :
    avg p q univ (fun A : Finset G => mark (∀ i∈I, ¬Disjoint A (B i))) = (1-q^m)^I.card := by
  have result := factor norm B apart I ∅ (by simp)
  simpa [prod_congr rfl (fun i hi => congrArg (fun t : ℕ => 1-q^t) (sizes i hi))] using result

#print axioms factor
#print axioms uniform

end Green39DisjointHitLaw
