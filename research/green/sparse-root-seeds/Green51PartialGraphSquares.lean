import Green51GraphAlternativeRoots

/-! # Squares of partially defined binary graphs with all nonzero differences covered -/

open scoped Pointwise

namespace Green51SparseRootExamples
open Green51OneHoleRoots Green51FibreGraphs Finset
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

def CompleteOn (S : Finset W) (f : W→V) := ∀ w : W, w≠0 → ∀ a : V,
    ∃ x∈S, x+w∈S ∧ f x+f (x+w)=a

omit [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype W] [Fintype V] [DecidableEq W] [DecidableEq V] in
theorem complete_mono {S T : Finset W} {f : W→V} (inc : S⊆T) (good : CompleteOn S f) : CompleteOn T f := by
  intro w nz a
  obtain ⟨x,hx,hy,h⟩ := good w nz a
  exact ⟨x,inc hx,inc hy,h⟩

def partialGraph (S : Finset W) (f : W→V) := S.image fun x => (x,f x)

omit [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype W] [Fintype V] in
theorem mem_partialGraph (S : Finset W) (f : W→V) (w : W) (a : V) :
    (w,a)∈partialGraph S f ↔ w∈S ∧ f w=a := by
  constructor
  · intro h
    obtain ⟨x,hx,eq⟩ := mem_image.mp h
    obtain rfl := congrArg Prod.fst eq
    exact ⟨hx,congrArg Prod.snd eq⟩
  · rintro ⟨h,rfl⟩
    exact mem_image.mpr ⟨w,h,rfl⟩

omit [Module (ZMod 2) V] [Module (ZMod 2) W] [Fintype W] [Fintype V] in
theorem partial_card (S : Finset W) (f : W→V) : (partialGraph S f).card=S.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)

omit [Fintype W] [Fintype V] in
theorem partial_square (S : Finset W) (f : W→V) (ne : S.Nonempty) (good : CompleteOn S f) (w : W) (a : V) :
    (w,a)∈partialGraph S f+partialGraph S f ↔ w≠0 ∨ a=0 := by
  constructor
  · intro hit
    by_cases h : w=0
    · subst w
      obtain ⟨⟨x,b⟩,hx,⟨y,c⟩,hy,eq⟩ := mem_add.mp hit
      have xy : x+y=0 := congrArg Prod.fst eq
      have same : x=y := add_right_cancel (xy.trans (ZModModule.add_self y).symm)
      subst y
      obtain ⟨_,rfl⟩ := (mem_partialGraph ..).mp hx
      obtain ⟨_,rfl⟩ := (mem_partialGraph ..).mp hy
      exact Or.inr ((congrArg Prod.snd eq).symm.trans (ZModModule.add_self _))
    · exact Or.inl h
  · intro allowed
    by_cases hw : w=0
    · obtain rfl := hw
      obtain rfl := allowed.resolve_left (by simp)
      obtain ⟨x,hx⟩ := ne
      have mem := (mem_partialGraph S f x (f x)).mpr ⟨hx,rfl⟩
      exact mem_add.mpr ⟨(x,f x),mem,(x,f x),mem,Prod.ext (ZModModule.add_self x) (ZModModule.add_self (f x))⟩
    · obtain ⟨x,hx,hy,eq⟩ := good w hw a
      exact mem_add.mpr ⟨(x,f x),(mem_partialGraph ..).mpr ⟨hx,rfl⟩,(x+w,f (x+w)),
        (mem_partialGraph ..).mpr ⟨hy,rfl⟩,Prod.ext (by change x+(x+w)=w; rw [←add_assoc,ZModModule.add_self,zero_add]) eq⟩

end Green51SparseRootExamples

#print axioms Green51SparseRootExamples.CompleteOn
#print axioms Green51SparseRootExamples.complete_mono
#print axioms Green51SparseRootExamples.partialGraph
#print axioms Green51SparseRootExamples.mem_partialGraph
#print axioms Green51SparseRootExamples.partial_card
#print axioms Green51SparseRootExamples.partial_square
