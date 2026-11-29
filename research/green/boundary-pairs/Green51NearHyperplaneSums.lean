import Green51CrossingHyperplanes

/-! # Sumsets with a unique almost contained hyperplane -/

open scoped Pointwise

namespace Green51BoundaryPairs
open Finset Green51HyperplaneForms Green51HyperplaneRoots Green51FibreGraphs
open scoped Classical Pointwise
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

noncomputable def near (l : G →ₗ[F] F) : Finset (Finset G) :=
  univ.filter fun T => (∃ A : Finset G, A+A=T) ∧ (plane l \ T).card=1 ∧
    4*((off l T).card+1)<Fintype.card G

noncomputable def outside (G : Type*) [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G] :
    Finset (Finset G) := univ.filter fun T => (∃ A : Finset G, A+A=T) ∧
      ∀ l : G →ₗ[F] F, l≠0 → ¬plane l ⊆ T

theorem near_outside (l : G →ₗ[F] F) (pl : l≠0) : near l ⊆ outside G := by
  intro T ht
  obtain ⟨root,hole,thin⟩ := (mem_filter.mp ht).2
  refine mem_filter.mpr ⟨mem_univ _,root,?_⟩
  intro m pm sub
  have zero : (plane m \ T).card=0 := by rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty]
  by_cases eq : l=m
  · rw [←eq,hole] at zero
    omega
  · have more := almost_contains_only pl pm eq T thin
    omega

theorem near_disjoint {l m : G →ₗ[F] F} (pl : l≠0) (pm : m≠0) (diff : l≠m) :
    Disjoint (near l) (near m) := by
  apply disjoint_left.mpr
  intro T ht hm
  have more := almost_contains_only pl pm diff T (mem_filter.mp ht).2.2.2
  have one := (mem_filter.mp hm).2.2.1
  omega

theorem equal_near {l m : G →ₗ[F] F} (pl : l≠0) (pm : m≠0) : (near l).card=(near m).card := by
  classical
  by_cases eq : l=m
  · rw [eq]
  obtain ⟨v,lv,mv⟩ : ∃ v, l v=1 ∧ m v=1 := by
    obtain ⟨x,lx,mx⟩ := separates pl eq
    obtain ⟨y,my,ly⟩ := separates pm (Ne.symm eq)
    exact ⟨x+y,by simp [map_add,lx,ly],by simp [map_add,mx,my]⟩
  let e := swap l m v lv mv
  let f := e.toEquiv.finsetCongr
  have val (z : G) : m (e z)=l z := swap_value l m v lv mv z
  have offMap (T : Finset G) : off m (f T)=f (off l T) := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    simp [f,mem_off,val]
  have missingMap (T : Finset G) : plane m \ f T=f (plane l \ T) := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    simp [f,mem_plane,val]
  have sees (T : Finset G) : f T ∈ near m ↔ T ∈ near l := by
    have root : (∃ A : Finset G, A+A=f T) ↔ ∃ A : Finset G, A+A=T := transport_sumset e T
    simp only [near,mem_filter,mem_univ,true_and,root,offMap,missingMap]
    simp [f]
  have same : (near l).map f.toEmbedding=near m := by
    ext B
    obtain ⟨T,rfl⟩ := f.surjective B
    simp [sees]
  rw [←same,card_map]

theorem near_total (l : G →ₗ[F] F) (pl : l≠0) :
    (Fintype.card G-1)*(near l).card ≤ (outside G).card := by
  classical
  let D := allForms G
  have dis : (D:Set (G →ₗ[F] F)).PairwiseDisjoint near :=
    fun a ha b hb ne => near_disjoint ((mem_all a).1 ha) ((mem_all b).1 hb) ne
  have sub : D.biUnion near ⊆ outside G := by
    intro T ht
    obtain ⟨m,hm,hT⟩ := mem_biUnion.mp ht
    exact near_outside m ((mem_all m).1 hm) hT
  have h := card_le_card sub
  rw [card_biUnion dis,sum_const_nat (m := (near l).card) (fun m hm => equal_near ((mem_all m).1 hm) pl)] at h
  simpa only [D,count_forms] using h

end Green51BoundaryPairs

#print axioms Green51BoundaryPairs.near
#print axioms Green51BoundaryPairs.outside
#print axioms Green51BoundaryPairs.near_outside
#print axioms Green51BoundaryPairs.near_disjoint
#print axioms Green51BoundaryPairs.equal_near
#print axioms Green51BoundaryPairs.near_total
