import Green51ShellEditReserve

/-! # Removing one endpoint of each rare pair along a selected set of directions -/

open scoped Pointwise

open Finset Green50Downsets Green51PopularLayers
open scoped Classical Pointwise
namespace Green51TwoPopular

noncomputable def firstEnds {n : ℕ} (A : Finset (Cube n)) (z : Cube n) : Finset (Cube n) :=
  (representatives A z).filter (fun x => Fintype.equivFin (Cube n) x < Fintype.equivFin (Cube n) (z+x))

theorem cancel_left {n : ℕ} (z x : Cube n) : z+(z+x)=x := by
  rw [←add_assoc,ZModModule.add_self,zero_add]

theorem half_edges {n : ℕ} (A : Finset (Cube n)) (z : Cube n) :
    2*(firstEnds A z).card ≤ (representatives A z).card := by
  let E := firstEnds A z
  let T := E.map (Equiv.addLeft z).toEmbedding
  have both : ∀ x∈E,x∈representatives A z := fun _ hx => (mem_filter.mp hx).1
  have shifts : ∀ x∈E,z+x∈representatives A z := by
    intro x hx
    obtain ⟨h,other⟩ := mem_filter.mp (both x hx)
    exact mem_filter.mpr ⟨other,(cancel_left z x).symm ▸ h⟩
  have dis : Disjoint E T := by
    apply disjoint_left.mpr
    intro y hy ht
    obtain ⟨x,hx,rfl⟩ := mem_map.mp ht
    have one := (mem_filter.mp hx).2
    have two := (mem_filter.mp hy).2
    change Fintype.equivFin (Cube n) (z+x)<Fintype.equivFin (Cube n) (z+(z+x)) at two
    rw [cancel_left] at two
    exact (not_lt_of_gt one) two
  have sub : E∪T⊆representatives A z := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact both x h
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp h;exact shifts y hy
  have bound := card_le_card sub
  rw [card_union_of_disjoint dis] at bound
  simpa [E,T,two_mul] using bound

theorem touches {n : ℕ} {A : Finset (Cube n)} {z x : Cube n} (nz : z≠0)
    (hx : x∈A) (hy : z+x∈A) : x∈firstEnds A z ∨ z+x∈firstEnds A z := by
  let eqv := Fintype.equivFin (Cube n)
  have distinct : eqv x≠eqv (z+x) := by
    intro h
    have h' : 0+x=z+x := (zero_add x).trans (eqv.injective h)
    exact nz (add_right_cancel h').symm
  rcases lt_or_gt_of_ne distinct with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,hy⟩,h⟩)
  · apply Or.inr
    unfold firstEnds representatives
    rw [mem_filter,mem_filter,cancel_left]
    exact ⟨⟨hy,hx⟩,h⟩

theorem erase_ends {n : ℕ} (A B : Finset (Cube n)) (nz : 0∉B) :
    ∃ A' ⊆ A, 2*A.card ≤ 2*A'.card + ∑ v∈B,(representatives A v).card ∧
      ∀ v∈B,v∉A'+A' := by
  let E := B.biUnion (firstEnds A)
  let A' := A\E
  have cost : 2*E.card≤∑ v∈B,(representatives A v).card := by
    have le := Nat.mul_le_mul_left 2 (card_biUnion_le (s:=B) (t:=firstEnds A))
    rw [Finset.mul_sum] at le
    exact le.trans (sum_le_sum (fun v _ => half_edges A v))
  have card := card_sdiff_add_card_inter A E
  have cap : (A∩E).card≤E.card := card_le_card inter_subset_right
  refine ⟨A',sdiff_subset,by dsimp [A'];omega,?_⟩
  intro v hv present
  have non : v≠0 := by rintro rfl;exact nz hv
  obtain ⟨x,hx,y,hy,xy⟩ := mem_add.mp present
  have cy : v+x=y := by
    rw [←xy,add_right_comm,ZModModule.add_self,zero_add]
  have hit := touches non (mem_sdiff.mp hx).1 (cy ▸ (mem_sdiff.mp hy).1)
  rw [cy] at hit
  rcases hit with h|h
  · exact (mem_sdiff.mp hx).2 (mem_biUnion.mpr ⟨v,hv,h⟩)
  · exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨v,hv,h⟩)

end Green51TwoPopular

#print axioms Green51TwoPopular.firstEnds
#print axioms Green51TwoPopular.cancel_left
#print axioms Green51TwoPopular.half_edges
#print axioms Green51TwoPopular.touches
#print axioms Green51TwoPopular.erase_ends
