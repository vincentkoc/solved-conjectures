import FernandesSubdirectFibres

/-! Generation in the original group and the graph obstruction for equal degrees. -/

set_option pp.fullNames true

namespace Arxiv.«2605.12342».GeneratingPairs

open Equiv.Perm Subgroup

theorem pair_image {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    (closure ({x,y}:Set G)).map f=closure ({f x,f y}:Set H) := by
  rw [MonoidHom.map_closure,Set.image_insert_eq,Set.image_singleton]

theorem gen_in_subgroup {G : Type*} [Group G] (H : Subgroup G) (x y : H) :
    generates x y ↔ closure ({x.val,y.val}:Set G)=H := by
  have he := pair_image H.subtype x y
  change closure ({x,y}:Set H)=⊤ ↔ _
  change (closure ({x,y}:Set H)).map H.subtype=closure ({x.val,y.val}:Set G) at he
  have ht : (⊤ : Subgroup H).map H.subtype=H := H.subtype.range_eq_map.symm.trans H.range_subtype
  constructor
  · intro h
    exact he.symm.trans ((congrArg (map H.subtype) h).trans ht)
  · intro h
    exact map_injective Subtype.val_injective (he.trans (h.trans ht.symm))

theorem onto_closure {G H : Type*} [Group G] [Group H] (f : G →* H) (x y : G) :
    Function.Surjective (f ∘ (closure ({x,y}:Set G)).subtype) ↔ generates (f x) (f y) := by
  let I := closure ({x,y}:Set G)
  change Function.Surjective (f.comp I.subtype) ↔ _
  rw [← MonoidHom.range_eq_top,MonoidHom.range_comp,I.range_subtype,pair_image]
  rfl

theorem gamma_projections {m n : ℕ} (hm : 2≤ m) (hn : 2≤n) :
    Function.Surjective (Prod.fst ∘ (gammaSubgroup m n).subtype) ∧
      Function.Surjective (Prod.snd ∘ (gammaSubgroup m n).subtype) := by
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  let _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  constructor
  · intro x
    obtain ⟨y,hy⟩ := (sign_surjective (α:=Fin n)) (sign x)
    exact ⟨⟨(x,y),(mem_equal_sign _).mpr hy.symm⟩,rfl⟩
  · intro y
    obtain ⟨x,hx⟩ := (sign_surjective (α:=Fin m)) (sign y)
    exact ⟨⟨(x,y),(mem_equal_sign _).mpr hx⟩,rfl⟩

theorem components_generate {m n : ℕ} (hm : 2≤ m) (hn : 2≤n) (x y : gammaSubgroup m n)
    (h : generates x y) : generates x.val.1 y.val.1 ∧ generates x.val.2 y.val.2 := by
  have he := (gen_in_subgroup _ x y).mp h
  constructor
  · apply (onto_closure (MonoidHom.fst (Sym m) (Sym n)) x.val y.val).mp
    change Function.Surjective (Prod.fst ∘ (closure ({x.val,y.val}:Set _)).subtype)
    rw [he]
    exact (gamma_projections hm hn).1
  · apply (onto_closure (MonoidHom.snd (Sym m) (Sym n)) x.val y.val).mp
    change Function.Surjective (Prod.snd ∘ (closure ({x.val,y.val}:Set _)).subtype)
    rw [he]
    exact (gamma_projections hm hn).2

theorem distinct_generation {m n : ℕ} (hm : 5≤ m) (hn : 2≤n) (hlt : n< m) (x y : gammaSubgroup m n) :
    generates x y ↔ generates x.val.1 y.val.1 ∧ generates x.val.2 y.val.2 := by
  refine ⟨components_generate (by omega) hn x y,?_⟩
  rintro ⟨hf,hs⟩
  apply (gen_in_subgroup _ x y).mpr
  apply full_of_distinct_degrees (m:=m) (n:=n) hm hlt (closure ({x.val,y.val}:Set _) )
  · apply (closure_le _).mpr
    intro a ha
    rcases Set.mem_insert_iff.mp ha with rfl|h
    · exact x.property
    · exact (Set.mem_singleton_iff.mp h) ▸ y.property
  · exact (onto_closure (MonoidHom.fst (Sym m) (Sym n)) x.val y.val).mpr hf
  · exact (onto_closure (MonoidHom.snd (Sym m) (Sym n)) x.val y.val).mpr hs

theorem proper_is_graph {n : ℕ} (hn : 5≤n) (I : Subgroup (Sym n × Sym n))
    (hI : I≤gammaSubgroup n n) (hx : Function.Surjective (Prod.fst ∘ I.subtype))
    (hy : Function.Surjective (Prod.snd ∘ I.subtype)) (hp : I≠gammaSubgroup n n) :
    ∃ e : Sym n ≃* Sym n, I=e.toMonoidHom.graph := by
  have hs := snd_injective_of_proper hn I hI hx hy hp
  have hi : Function.Injective (Prod.fst ∘ I.subtype) := by
    apply (Finite.injective_iff_surjective_of_equiv (Equiv.ofBijective _ ⟨hs,hy⟩)).mpr hx
  obtain ⟨e,he⟩ := MonoidHom.exists_mulEquiv_range_eq_graph (f:=I.subtype) hx hy
    (fun x y => ⟨fun h => congrArg (Prod.snd ∘ I.subtype) (hi h),
      fun h => congrArg (Prod.fst ∘ I.subtype) (hs h)⟩)
  exact ⟨e,I.range_subtype ▸ he⟩

#print axioms Arxiv.«2605.12342».GeneratingPairs.distinct_generation
#print axioms Arxiv.«2605.12342».GeneratingPairs.proper_is_graph

end Arxiv.«2605.12342».GeneratingPairs
