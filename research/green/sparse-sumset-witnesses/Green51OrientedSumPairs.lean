import Green51PairedMultiplicitySteps

/-! # Disjoint unordered representations of a prescribed nonzero sum -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers Green51AffineMultiplicity
open scoped Classical Pointwise
namespace Green51SparseExtraction

def edgeStarts {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (i : Fin n) : Finset (Cube n) :=
  (representatives A z).filter (fun x => x i=0)

def ends {n : ℕ} (z x : Cube n) : Finset (Cube n) := {x,z+x}

theorem edge_size {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (i : Fin n) (h : z i=1) :
    2*(edgeStarts A z i).card = (representatives A z).card := matched_halves A z i h

theorem edge_inside {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (i : Fin n) :
    ∀ x∈edgeStarts A z i,ends z x⊆A := by
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp (mem_filter.mp hx).1
  simpa only [ends,insert_subset_iff,singleton_subset_iff] using And.intro u v

theorem edge_disjoint {n : ℕ} (A : Finset (Cube n)) (z : Cube n) (i : Fin n) (zi : z i=1) :
    (edgeStarts A z i:Set (Cube n)).PairwiseDisjoint (ends z) := by
  intro x hx y hy ne
  have x0 := (mem_filter.mp hx).2
  have y0 := (mem_filter.mp hy).2
  have nx : z+x ≠ y := by
    intro h
    have w := congrFun h i
    simp only [Pi.add_apply,zi,x0,y0,add_zero] at w
    exact one_ne_zero w
  have ny : z+y ≠ x := by
    intro h
    have w := congrFun h i
    simp only [Pi.add_apply,zi,x0,y0,add_zero] at w
    exact one_ne_zero w
  apply Finset.disjoint_left.mpr
  intro a ha hb
  simp only [ends,mem_insert,mem_singleton] at ha hb
  rcases ha with rfl|rfl <;> rcases hb with h|h
  · exact ne h
  · exact ny h.symm
  · exact nx h
  · exact ne (add_left_cancel h)

theorem edge_detection {n : ℕ} (A B : Finset (Cube n)) (sub : B⊆A) (z : Cube n)
    (i : Fin n) (zi : z i=1) :
    z∈B+B ↔ ∃ x∈edgeStarts A z i,ends z x⊆B := by
  constructor
  · intro hz
    obtain ⟨x,hx⟩ := card_pos.mp ((one_pair B z).mpr hz)
    obtain ⟨u,v⟩ := mem_filter.mp hx
    have pick (y : Cube n) (hy : y∈B) (vy : z+y∈B) (y0 : y i=0) :
        ∃ a∈edgeStarts A z i,ends z a⊆B :=
      ⟨y,mem_filter.mpr ⟨mem_filter.mpr ⟨sub hy,sub vy⟩,y0⟩,by simpa only [ends,insert_subset_iff,singleton_subset_iff] using And.intro hy vy⟩
    by_cases x0 : x i=0
    · exact pick x u v x0
    · have x1 : x i=1 := (show ∀ a:ZMod 2,a≠0 → a=1 by decide) _ x0
      apply pick (z+x) v
      · simpa only [←add_assoc,ZModModule.add_self,zero_add] using u
      · rw [Pi.add_apply,zi,x1]
        decide
  · rintro ⟨x,_,keep⟩
    apply (one_pair B z).mp
    apply card_pos.mpr
    exact ⟨x,mem_filter.mpr ⟨keep (by simp [ends]),keep (by simp [ends])⟩⟩

end Green51SparseExtraction

#print axioms Green51SparseExtraction.edgeStarts
#print axioms Green51SparseExtraction.ends
#print axioms Green51SparseExtraction.edge_size
#print axioms Green51SparseExtraction.edge_inside
#print axioms Green51SparseExtraction.edge_disjoint
#print axioms Green51SparseExtraction.edge_detection
