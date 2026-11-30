import Erdos722BernoulliMarkWeights

/-! Independent marks outside a compatible target remove at most one
bounded neighbourhood per mark. Their surviving inner candidates have
independent Bernoulli coordinates. -/
namespace Erdos722.UnavoidableOverlap
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X]

def isolated (R : X → X → Prop) (P : Finset X) : Finset X :=
  P.filter fun x => ∀ y∈P,x≠y → ¬R x y

def safe (R : X → X → Prop) (T O : Finset X) : Finset X :=
  T.filter fun x => ∀ y∈O,¬R x y

def compatible (R : X → X → Prop) (T : Finset X) : Prop :=
  ∀ x∈T,∀ y∈T,x≠y → ¬R x y

theorem isolated_compatible (R : X → X → Prop) (P : Finset X) : compatible R (isolated R P) := by
  intro x hx y hy ne
  exact (mem_filter.mp hx).2 y (mem_filter.mp hy).1 ne

theorem safe_card {R : X → X → Prop} (T O : Finset X) {C : ℕ}
    (deg : ∀ y∈O,(T.filter fun x => R x y).card≤C) :
    T.card≤(safe R T O).card+O.card*C := by
  have sub : T\safe R T O⊆O.biUnion (fun y => T.filter fun x => R x y) := by
    intro x hx
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hx
    have bad : ¬∀ y∈O,¬R x y := fun ok => hn (mem_filter.mpr ⟨ht,ok⟩)
    push Not at bad
    obtain ⟨y,hy,rel⟩ := bad
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨ht,rel⟩⟩
  have h := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum deg))
  simp only [sum_const,nsmul_eq_mul] at h
  have inc : safe R T O⊆T := filter_subset ..
  rw [card_sdiff_of_subset inc] at h
  change T.card-(safe R T O).card≤O.card*C at h
  omega

theorem kept_marks {R : X → X → Prop} {T O Q : Finset X} (inc : Q⊆T) (ok : compatible R T) :
    Q∩safe R T O⊆isolated R (O∪Q)∩T := by
  intro x hx
  obtain ⟨hq,hs⟩ := mem_inter.mp hx
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨mem_union_right _ hq,?_⟩,inc hq⟩
  intro y hy ne
  rcases mem_union.mp hy with ho|hq'
  · exact (mem_filter.mp hs).2 y ho
  · exact ok x (inc hq) y (inc hq') ne

omit [DecidableEq X] in
theorem average_eq_on {q : ℝ} {V : Finset X} {f g : Finset X → ℝ} (h : ∀ P⊆V,f P=g P) :
    average V q f=average V q g := sum_congr rfl fun P hp => congrArg (fun u => weight q V P*u) (h P (mem_powerset.mp hp))

theorem average_restrict {V U : Finset X} (sub : U⊆V) (q : ℝ) (f : Finset X → ℝ) :
    average V q (fun P => f (P∩U))=average U q f := by
  have cover : (V\U)∪U=V := sdiff_union_of_subset sub
  conv_lhs => rw [←cover,average_union sdiff_disjoint]
  calc
    _=average (V\U) q (fun _ => average U q f) := by
      apply average_eq_on
      intro P hp
      apply average_eq_on
      intro Q hq
      have e : (P∪Q)∩U=Q := by
        ext x
        constructor
        · intro h
          obtain ⟨both,hu⟩ := mem_inter.mp h
          rcases mem_union.mp both with p|a
          · exact False.elim ((mem_sdiff.mp (hp p)).2 hu)
          · exact a
        · intro h
          exact mem_inter.mpr ⟨mem_union_right _ h,hq h⟩
      rw [e]
    _=_ := average_const ..

#print axioms isolated_compatible
#print axioms safe_card
#print axioms kept_marks
#print axioms average_restrict
end
end Erdos722.UnavoidableOverlap
