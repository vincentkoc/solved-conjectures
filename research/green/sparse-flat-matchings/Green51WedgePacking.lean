import Green51SparseGraphPacking

/-! # Removing disjoint wedges leaves a matching -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V : Type*} [DecidableEq V]

noncomputable def wedge_set (E : Finset (Finset V)) : Finset (Finset V) :=
  ((E ×ˢ E).filter fun p => p.1 ≠ p.2 ∧ ¬Disjoint p.1 p.2).image fun p => p.1 ∪ p.2

theorem wedge_size {E : Finset (Finset V)} (two : ∀ e ∈ E, e.card = 2)
    {w : Finset V} (hw : w ∈ wedge_set E) : w.card = 3 := by
  obtain ⟨⟨e,f⟩, h, rfl⟩ := mem_image.mp hw
  obtain ⟨hp, ne, nd⟩ := mem_filter.mp h
  obtain ⟨he,hf⟩ := mem_product.mp hp
  have one := card_pos.mpr (not_disjoint_iff_nonempty_inter.mp nd)
  change 0 < (e ∩ f).card at one
  have sub : e ∩ f ⊂ e := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, ?_⟩
    intro eq
    have ef : e ⊆ f := fun x hx => (mem_inter.mp (eq.symm ▸ hx)).2
    exact ne (eq_of_subset_of_card_le ef (by rw [two _ he,two _ hf]))
  have lt := card_lt_card sub
  have id := card_union_add_card_inter e f
  change (e ∪ f).card = 3
  rw [two _ he,two _ hf] at id
  rw [two _ he] at lt
  omega

theorem packing_decomposition (E : Finset (Finset V)) (b : ℕ)
    (two : ∀ e ∈ E, e.card = 2) (degree_le : ∀ v : V, (E.filter (v ∈ ·)).card ≤ b) :
    ∃ W ⊆ wedge_set E, separated W ∧ ∃ M ⊆ E, separated M ∧
      E.card ≤ M.card + (W.card * 3) * b := by
  classical
  obtain ⟨W, sub, sep, maxW⟩ := maximal_family (wedge_set E)
  let C := W.biUnion id
  let M := E.filter (fun e => Disjoint e C)
  have size : C.card ≤ W.card * 3 :=
    card_biUnion_le_card_mul _ _ _ (fun w hw => (wedge_size two (sub hw)).le)
  have sepM : separated M := by
    intro e he f hf ne
    obtain ⟨heE,heC⟩ := mem_filter.mp he
    obtain ⟨hfE,hfC⟩ := mem_filter.mp hf
    by_contra nd
    have mem : e ∪ f ∈ wedge_set E := mem_image.mpr
      ⟨(e,f),mem_filter.mpr ⟨mem_product.mpr ⟨heE,hfE⟩,ne,nd⟩,rfl⟩
    have dis : Disjoint (e ∪ f) C := Finset.disjoint_union_left.mpr ⟨heC,hfC⟩
    have each {w} (hw : w ∈ W) : w ⊆ C := fun v hv => mem_biUnion.mpr ⟨w,hw,hv⟩
    rcases maxW _ mem with own | ⟨w,hw,bad⟩
    · have h0 := disjoint_self.mp (dis.mono_right (each own))
      have h3 := wedge_size two mem
      rw [h0] at h3
      simp at h3
    · exact bad (dis.mono_right (each hw))
  refine ⟨W,sub,sep,M,filter_subset _ _,sepM,?_⟩
  have sum := card_filter_add_card_filter_not (s:=E) (fun e => Disjoint e C)
  have bound := hit_bound E C b (fun v _ => degree_le v)
  change E.card ≤ (E.filter (fun e => Disjoint e C)).card + _
  have lim := Nat.mul_le_mul_right b size
  omega

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.wedge_set
#print axioms Green51SparseFlatMatchings.wedge_size
#print axioms Green51SparseFlatMatchings.packing_decomposition
