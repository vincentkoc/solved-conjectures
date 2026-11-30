import Green39ForcedBernoulliSampling
import Green39IndependentHitting

/-! # Forcing an occupied point and an empty forward window in an independent sample -/

open Finset Green39ForcedBernoulliSampling Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical

namespace Green39GapConditioning

variable {X : Type*} [Fintype X] [DecidableEq X]

def occurs (a : X) (B A : Finset X) : Prop := a∈A ∧ Disjoint A B
def force (a : X) (B A : Finset X) : Finset X := insert a (A\B)

theorem law {p q : ℝ} (norm : p+q=1) (a : X) (B : Finset X) (away : a∉B)
    (f : Finset X → ℝ) :
    avg p q univ (fun A => if occurs a B A then f A else 0)=
      (p*q^B.card)*avg p q univ (fun A => f (force a B A)) := by
  classical
  let W := insert a B
  have sub : {a}⊆W := singleton_subset_iff.mpr (mem_insert_self ..)
  have h := overwrite norm W Wᶜ {a} disjoint_compl_right sub f
  have eq (A : Finset X) : A∩W={a} ↔ occurs a B A := by
    constructor
    · intro same
      have mem : a∈A∩W := by rw [same];simp
      refine ⟨(mem_inter.mp mem).1,disjoint_left.mpr ?_⟩
      intro b hb bb
      have x : b∈A∩W := mem_inter.mpr ⟨hb,mem_insert_of_mem bb⟩
      rw [same,mem_singleton] at x
      exact away (x ▸ bb)
    · rintro ⟨has,sep⟩
      ext x
      by_cases e : x=a
      · subst x;simp [W,has]
      · simp only [mem_inter,mem_singleton,W,mem_insert,e,false_or,iff_false]
        exact fun hx => disjoint_left.mp sep hx.1 hx.2
  have fix (A : Finset X) : {a}∪(A\W)=force a B A := by ext x;by_cases e : x=a <;> simp [W,force,e]
  have full : W∪Wᶜ=univ := by ext x;simp
  simpa only [full,eq,fix,card_singleton,pow_one,W,
    card_insert_of_notMem away,Nat.add_sub_cancel] using h

theorem probability {p q : ℝ} (norm : p+q=1) (a : X) (B : Finset X) (away : a∉B) :
    avg p q univ (fun A => mark (occurs a B A))=p*q^B.card := by
  have h := law norm a B away (fun _ => (1:ℝ))
  simpa only [mark,constant norm,mul_one] using h

omit [Fintype X] in
theorem incompatible {a b : X} {B C : Finset X} (different : b≠a) (cross : a∈C ∨ b∈B)
    (A : Finset X) : ¬ occurs b C (force a B A) := by
  rintro ⟨mem,clear⟩
  rcases cross with ha|hb
  · exact disjoint_left.mp clear (mem_insert_self ..) ha
  · exact (mem_sdiff.mp ((mem_insert.mp mem).resolve_left different)).2 hb

omit [Fintype X] in
theorem compatible {a b : X} {B C : Finset X} (different : b≠a) (ab : a∉C) (ba : b∉B)
    (A : Finset X) : occurs b C (force a B A) ↔ occurs b (C\B) A := by
  simp only [occurs,force,mem_insert,different,false_or,mem_sdiff,ba,not_false_eq_true,and_true,
    Finset.disjoint_insert_left,ab,true_and]
  apply and_congr_right;intro _
  simp only [Finset.disjoint_left,mem_sdiff]
  tauto

omit [Fintype X] in
theorem shared {a : X} {B C : Finset X} (away : a∉C) (A : Finset X) :
    occurs a C (force a B A) ↔ Disjoint A (C\B) := by
  simp only [occurs,force,mem_insert_self,true_and,Finset.disjoint_insert_left,away]
  simp only [Finset.disjoint_left,mem_sdiff]
  tauto

#print axioms law
#print axioms probability
#print axioms compatible
#print axioms shared

end Green39GapConditioning
