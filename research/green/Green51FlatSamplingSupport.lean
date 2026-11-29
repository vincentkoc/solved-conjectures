import Green51FlatDeletionMatching

/-! # The unique set of endpoints supporting a flat -/

open Finset Green51TenDimensions
open scoped Classical Pointwise
namespace Green51FlatDeletions
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

/-- A flat of dimension at least three has a unique minimal set of supporting labels. -/
theorem support_of_flat {A : Finset G} (free : ¬FlatAt A 0) (W : Submodule F G) (t : G)
    (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A)) (high : 3≤Module.finrank F W) :
    ∃! B : Finset G,B⊆A ∧ B.card=2^(Module.finrank F W+1) ∧
      ∀C⊆A, (t +ᵥ (W : Set G) ⊆ ↑(C+C)) ↔ B⊆C := by
  classical
  obtain ⟨e,ea,_,hits⟩ := matching free W t inside high
  let B := univ.map e
  have sub : B⊆A := by rintro y hy;obtain ⟨i,_,rfl⟩:=mem_map.mp hy;exact ea i
  have eq (C : Finset G) (ca : C⊆A) : (t +ᵥ (W : Set G) ⊆ ↑(C+C)) ↔ B⊆C := by
    constructor
    · intro included z hz
      obtain ⟨⟨w,b⟩,_,rfl⟩ := mem_map.mp hz
      have pair := (hits C ca w).mp (included ⟨w.val,w.property,rfl⟩)
      cases b <;> first | exact pair.1 | exact pair.2
    · rintro keep z ⟨w,hw,rfl⟩
      apply (hits C ca (⟨w,hw⟩ : W)).mpr
      exact ⟨keep (mem_map.mpr ⟨_,mem_univ _,rfl⟩),keep (mem_map.mpr ⟨_,mem_univ _,rfl⟩)⟩
  refine ⟨B,⟨sub,?_,eq⟩,?_⟩
  · simp only [B,card_map,card_univ,Fintype.card_prod,Fintype.card_bool,pow_succ]
    rw [Module.card_eq_pow_finrank (K:=F),ZMod.card]
  · intro C h
    exact Subset.antisymm ((h.2.2 B sub).mp ((eq B sub).mpr Subset.rfl))
      ((eq C h.1).mp ((h.2.2 C h.1).mpr Subset.rfl))

/-- Count fixed-size deletions preserving the entire flat. -/
theorem sample_flat {A : Finset G} (free : ¬FlatAt A 0) (W : Submodule F G) (t : G)
    (inside : t +ᵥ (W : Set G) ⊆ ↑(A+A)) (high : 3≤Module.finrank F W) (h : ℕ) :
    ((A.powersetCard h).filter fun R => t +ᵥ (W : Set G) ⊆ ↑((A\R)+(A\R))).card =
      (A.card-2^(Module.finrank F W+1)).choose h := by
  classical
  obtain ⟨B,⟨sub,sz,support⟩,_⟩ := support_of_flat free W t inside high
  have eq : ((A.powersetCard h).filter fun R => t +ᵥ (W : Set G) ⊆ ↑((A\R)+(A\R))) =
      (A\B).powersetCard h := by
    ext R
    rw [mem_filter,mem_powersetCard,mem_powersetCard,support _ sdiff_subset]
    constructor
    · rintro ⟨⟨ra,size⟩,br⟩
      exact ⟨fun z hz => mem_sdiff.mpr ⟨ra hz,fun bz => (mem_sdiff.mp (br bz)).2 hz⟩,size⟩
    · rintro ⟨rsub,size⟩
      refine ⟨⟨rsub.trans sdiff_subset,size⟩,fun z hz => mem_sdiff.mpr ⟨sub hz,?_⟩⟩
      exact fun rz => (mem_sdiff.mp (rsub rz)).2 hz
  rw [eq,card_powersetCard,card_sdiff_of_subset sub,sz]

end Green51FlatDeletions
#print axioms Green51FlatDeletions.support_of_flat
#print axioms Green51FlatDeletions.sample_flat
