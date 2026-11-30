import Green51NestedDeletionSlices

/-! # Sampling inside one cell of a partition -/

open scoped Pointwise

open Finset Green51HereditaryEditRadius
namespace Green51ThinnedSumsetInterval
open scoped Classical

noncomputable def restriction_family {V : Type*} [DecidableEq V] (P X : Finset V) (s : ℕ) (D : Finset (Finset V)) :=
  (P.powersetCard s).filter fun A => A∩X ∈ D

theorem restriction_count {V : Type*} [DecidableEq V] {P X : Finset V} (xp : X⊆P) {a s : ℕ} (sa : a≤ s)
    (D : Finset (Finset V)) (sizes : D⊆X.powersetCard a) :
    (restriction_family P X s D).card=D.card*(P\X).card.choose (s-a) := by
  classical
  let Y := (P\X).powersetCard (s-a)
  have join (A : Finset V) : (A∩X)∪(A\X)=A := by ext x;by_cases h : x∈X <;> simp [h]
  have clean (u v : Finset V) (hu : u∈D) (hv : v∈Y) : (u∪v)∩X=u ∧ (u∪v)\X=v := by
    have uX := (mem_powersetCard.mp (sizes hu)).1
    have vX := (mem_powersetCard.mp hv).1
    constructor <;> ext x <;> by_cases m : x∈X
    · have nv : x∉v := fun h => (mem_sdiff.mp (vX h)).2 m
      simp [m,nv]
    · have nu : x∉u := fun h => m (uX h)
      simp [m,nu]
    · have nv : x∉v := fun h => (mem_sdiff.mp (vX h)).2 m
      simp [m,nv]
    · have nu : x∉u := fun h => m (uX h)
      simp [m,nu]
  have bij : (restriction_family P X s D).card=(D×ˢY).card := by
    apply card_bij' (fun A _ => (A∩X,A\X)) (fun p _ => p.1∪p.2)
    · intro A h
      obtain ⟨ha,hd⟩ := mem_filter.mp h
      have size := (mem_powersetCard.mp ha).2
      have cap := (mem_powersetCard.mp (sizes hd)).2
      refine mem_product.mpr ⟨hd,mem_powersetCard.mpr ⟨?_,?_⟩⟩
      · intro x hx
        obtain ⟨a,b⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨(mem_powersetCard.mp ha).1 a,b⟩
      · change (A\X).card=s-a
        have sum := card_sdiff_add_card_inter A X
        omega
    · rintro ⟨u,v⟩ h
      obtain ⟨hu,hv⟩ := mem_product.mp h
      obtain ⟨ux,us⟩ := mem_powersetCard.mp (sizes hu)
      obtain ⟨vy,vs⟩ := mem_powersetCard.mp hv
      have dis : Disjoint u v := disjoint_left.mpr fun x h k => (mem_sdiff.mp (vy k)).2 (ux h)
      refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (ux.trans xp) (vy.trans sdiff_subset),?_⟩,?_⟩
      · change (u∪v).card=s
        rw [card_union_of_disjoint dis,us,vs];omega
      · simpa only [(clean u v hu hv).1] using hu
    · exact fun A _ => join A
    · rintro ⟨u,v⟩ h
      obtain ⟨hu,hv⟩ := mem_product.mp h
      exact Prod.ext (clean u v hu hv).1 (clean u v hu hv).2
  simpa only [card_product,Y,card_powersetCard] using bij

noncomputable def occupation_slice {V : Type*} [DecidableEq V] (P X : Finset V) (s a : ℕ) :=
  (P.powersetCard s).filter fun A => (A∩X).card=a

theorem occupation_count {V : Type*} [DecidableEq V] {P X : Finset V} (xp : X⊆P) {a s : ℕ} (sa : a≤ s) :
    (occupation_slice P X s a).card=X.card.choose a*(P\X).card.choose (s-a) := by
  have eq : occupation_slice P X s a=restriction_family P X s (X.powersetCard a) := by
    ext A
    simp [occupation_slice,restriction_family,inter_subset_right]
  rw [eq,restriction_count xp sa _ Subset.rfl,card_powersetCard]

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.restriction_family
#print axioms Green51ThinnedSumsetInterval.restriction_count
#print axioms Green51ThinnedSumsetInterval.occupation_slice
#print axioms Green51ThinnedSumsetInterval.occupation_count
