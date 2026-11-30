import FormalConjecturesForMathlib.Combinatorics.Basic
import Green27MixedSumMinimum

namespace Green27ProjectedUniquePairs

open Finset

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]
  [DecidableEq H]

/-- A designated unordered pair is alone in its sum fibre. -/
def Isolated (A : Finset G) (b c : G) : Prop :=
  b ∈ A ∧ c ∈ A ∧ ∀ x ∈ A, ∀ y ∈ A, x+y=b+c →
    (x=b ∧ y=c) ∨ (x=c ∧ y=b)

theorem has_unique (A : Finset G) :
    ¬ HasNoUniqueRepresentation A ↔ ∃ b c, Isolated A b c := by
  classical
  change (allUniqueSums (A : Set G) ≠ ∅) ↔ _
  rw [← Set.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨z,⟨b,c⟩,hb,hc,eq,h⟩
    exact ⟨b,c,hb,hc,fun x hx y hy e => h x hx y hy (e.trans eq)⟩
  · rintro ⟨b,c,hb,hc,h⟩
    exact ⟨b+c,(b,c),hb,hc,rfl,h⟩

/-- The pair-equality property used of a Freiman homomorphism. -/
def Preserves (A : Finset G) (φ : G → H) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ b ∈ A, ∀ c ∈ A, x+y=b+c → φ x+φ y=φ b+φ c

/-- An isolated projected pair and a unique mixed sum in its two fibres
give an isolated original unordered pair, also when the two fibres coincide. -/
theorem lift_pair {A : Finset G} {φ : G → H} (map : Preserves A φ)
    {u v : H} (isolated : Isolated (A.image φ) u v)
    (mixed : Green27MixedSumMinimum.Unique (A.filter fun x => φ x=u)
      (A.filter fun x => φ x=v)) : ¬ HasNoUniqueRepresentation A := by
  obtain ⟨b,hb,c,hc,h⟩ := mixed
  obtain ⟨bb,bu⟩ := mem_filter.mp hb
  obtain ⟨cc,cv⟩ := mem_filter.mp hc
  apply (has_unique A).mpr
  refine ⟨b,c,bb,cc,?_⟩
  intro x hx y hy eq
  have q := map x hx y hy b bb c cc eq
  rw [bu,cv] at q
  obtain e|e := isolated.2.2 (φ x) (mem_image_of_mem _ hx) (φ y) (mem_image_of_mem _ hy) q
  · exact Or.inl (h x (mem_filter.mpr ⟨hx,e.1⟩) y (mem_filter.mpr ⟨hy,e.2⟩) eq)
  · exact Or.inr (h y (mem_filter.mpr ⟨hy,e.2⟩) x (mem_filter.mpr ⟨hx,e.1⟩)
      ((add_comm y x).trans eq)).symm

end Green27ProjectedUniquePairs

#print axioms Green27ProjectedUniquePairs.Isolated
#print axioms Green27ProjectedUniquePairs.has_unique
#print axioms Green27ProjectedUniquePairs.Preserves
#print axioms Green27ProjectedUniquePairs.lift_pair
