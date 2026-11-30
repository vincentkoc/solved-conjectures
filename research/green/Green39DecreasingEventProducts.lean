import Green39ForcedBernoulliSampling
import Green39IndependentHitting

/-! # Positive association of decreasing events in a Bernoulli sample -/

open Finset Green39WeightedSubsetAverage Green39ForcedBernoulliSampling Green39IndependentHitting
open scoped Classical

namespace Green39DecreasingEventProducts

variable {X : Type*} [Fintype X] [DecidableEq X]

private theorem weight_pair (s t : ℝ) (A B : Finset X) :
    let w := fun C : Finset X => s^C.card*t^(Fintype.card X-C.card)
    w A*w B=w (A∪B)*w (A∩B) := by
  intro w
  have card := card_union_add_card_inter A B
  have complements : (Fintype.card X-A.card)+(Fintype.card X-B.card)=
      (Fintype.card X-(A∪B).card)+(Fintype.card X-(A∩B).card) := by
    have := card_le_univ A;have := card_le_univ B
    have := card_le_univ (A∪B);have := card_le_univ (A∩B);omega
  dsimp [w]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (s^((A∪B).card)),←pow_add,←pow_add,←pow_add,←pow_add,card,complements]

theorem correlation {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    (f g : Finset X → ℝ) (fp : 0≤f) (gp : 0≤g) (fd : Antitone f) (gd : Antitone g) :
    avg s t univ f * avg s t univ g ≤ avg s t univ (fun A => f A*g A) := by
  let w := fun A : Finset X => s^A.card*t^(Fintype.card X-A.card)
  have wn : 0≤w := fun A => by dsimp [w];positivity
  have eq := fkg (α:=(Finset X)ᵒᵈ) f g w wn fp gp (fun _ _ h => fd h) (fun _ _ h => gd h) (fun A B => (weight_pair s t A B).le)
  have total : ∑ A : Finset X,w A=1 := by
    have one := constant norm (univ : Finset X) 1
    simpa only [avg,powerset_univ,card_univ,mul_one,w] using one
  change (∑ A : Finset X,w A*f A)*(∑ A : Finset X,w A*g A)≤(∑ A : Finset X,w A)*∑ A : Finset X,w A*(f A*g A) at eq
  rw [total,one_mul] at eq
  simpa only [w,avg,powerset_univ,card_univ] using eq

theorem product {I : Type*} {s t : ℝ} (norm : s+t=1) (sp : 0 ≤ s) (tp : 0 ≤ t)
    (P : I → Finset X → Prop) (down : ∀ i,∀ {A B : Finset X}, A⊆B → P i B → P i A) (D : Finset I) :
    ∏ i∈D,avg s t univ (fun A => mark (P i A)) ≤ avg s t univ (fun A => mark (∀ i∈D,P i A)) := by
  classical
  have mark_anti (Q : Finset X → Prop) (q : ∀ {A B : Finset X}, A⊆B → Q B → Q A) :
      Antitone (fun A => mark (Q A)) := by
    intro A B sub
    by_cases yes : Q B
    · simp [mark,yes,q sub yes]
    · simpa [mark,yes] using nonneg_mark (Q A)
  induction D using Finset.induction_on with
  | empty => simp [mark,constant norm]
  | @insert d D fresh ih =>
    let f := fun A => mark (P d A)
    let g := fun A => mark (∀ i∈D,P i A)
    have hg : Antitone g := mark_anti _ (fun sub all i hi => down i sub (all i hi))
    have h := correlation norm sp tp f g (fun _ => nonneg_mark _) (fun _ => nonneg_mark _)
      (mark_anti _ (down d)) hg
    have positive : 0≤avg s t univ f := by
      unfold avg
      exact sum_nonneg fun A _ => mul_nonneg (mul_nonneg (pow_nonneg sp _) (pow_nonneg tp _)) (nonneg_mark _)
    rw [prod_insert fresh]
    apply (mul_le_mul_of_nonneg_left ih positive).trans
    apply h.trans_eq
    apply congr_avg
    intro A _
    by_cases hd : P d A <;> by_cases rest : ∀ i∈D,P i A <;>
      simp [f,g,mark,hd,rest]

#print axioms correlation
#print axioms product

end Green39DecreasingEventProducts
