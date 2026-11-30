import Green39GapConditioning

/-! # The expected change in another gap after conditioning on one gap -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39GapConditioning
open Green39IndependentHitting
open scoped Classical

namespace Green39GapInfluences

variable {X : Type*} [Fintype X] [DecidableEq X]

noncomputable def changeProb (p q : ℝ) (a : X) (B : Finset X) (b : X) (C : Finset X) : ℝ :=
  avg p q univ fun A => mark (¬(occurs b C A ↔ occurs b C (force a B A)))

private theorem monotone_mark {P Q : Prop} (h : P → Q) :
    mark (¬(P ↔ Q)) = mark Q-mark P := by
  by_cases hp : P
  · simp [mark,hp,h hp]
  · by_cases hq : Q <;> simp [mark,hp,hq]

theorem clash {p q : ℝ} (norm : p+q=1) {a b : X} {B C : Finset X}
    (diff : b≠a) (cross : a∈C ∨ b∈B) (bc : b∉C) :
    changeProb p q a B b C=p*q^C.card := by
  unfold changeProb
  simp only [iff_false_right (incompatible diff cross _),not_not]
  exact probability norm b C bc

theorem distinct {p q : ℝ} (norm : p+q=1) {a b : X} {B C : Finset X}
    (diff : b≠a) (ac : a∉C) (ba : b∉B) (bc : b∉C) :
    changeProb p q a B b C=p*q^(C\B).card-p*q^C.card := by
  have stable (A : Finset X) : occurs b C A → occurs b (C\B) A :=
    fun t => ⟨t.1,t.2.mono_right sdiff_subset⟩
  unfold changeProb
  simp_rw [compatible diff ac ba,monotone_mark (stable _)]
  have h := linear p q 1 (-1) univ (fun A : Finset X => mark (occurs b (C\B) A)) (fun A => mark (occurs b C A))
  have inside : b∉C\B := fun v => bc (mem_sdiff.mp v).1
  simpa only [one_mul,neg_one_mul,←sub_eq_add_neg,probability norm b _ inside,probability norm b _ bc] using h

theorem coincident {p q : ℝ} (norm : p+q=1) {a : X} {B C : Finset X} (ac : a∉C) :
    changeProb p q a B a C=q^(C\B).card-p*q^C.card := by
  have stable (A : Finset X) : occurs a C A → Disjoint A (C\B) :=
    fun t => t.2.mono_right sdiff_subset
  unfold changeProb
  simp_rw [shared ac,monotone_mark (stable _)]
  have h := linear p q 1 (-1) univ (fun A : Finset X => mark (Disjoint A (C\B))) (fun A => mark (occurs a C A))
  simpa only [one_mul,neg_one_mul,←sub_eq_add_neg,avoid norm,univ_inter,probability norm a _ ac] using h

#print axioms clash
#print axioms distinct
#print axioms coincident

end Green39GapInfluences
