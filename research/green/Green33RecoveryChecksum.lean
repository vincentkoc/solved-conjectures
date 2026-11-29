import Green33RecoveryCells

/-! Near-full coverage forces a checksum on almost every matching. -/
open Finset
open scoped BigOperators Pointwise
namespace Green33LiftRecovery
variable {V C H : Type*} [DecidableEq V] [Fintype C] [AddCommGroup C] [DecidableEq C]
  [Fintype H] [AddCommGroup H] [DecidableEq H]

def shifted (π : H →+ C) (x : V → H) (f : V → π.ker) (a : V) : H := x a+(f a : H)

omit [DecidableEq V] [Fintype C] [DecidableEq C] [Fintype H] [DecidableEq H] in
theorem same_labels (π : H →+ C) (x : V → H) (f : V → π.ker) :
    π ∘ shifted π x f=π ∘ x := by
  funext a
  simp only [Function.comp_apply,shifted,map_add,AddMonoidHom.mem_ker.mp (f a).property,add_zero]

omit [DecidableEq V] in
private theorem sum_in_row (π : H →+ C) (onto : Function.Surjective π)
    (B : Finset V) (l : V → C) (x : V → H) (labels : π ∘ x=l) (c : C)
    (n : (pairs B l c).card=Fintype.card π.ker) (covers : c∈fullRows π B x) :
    ∑ p ∈ pairs B l c, ∑ a ∈ p,x a = ∑ y ∈ fibre π c,y := by
  subst l
  have eq := full_image covers
  have size : ((pairs B (π ∘ x) c).image fun p => ∑ a ∈ p,x a).card=(pairs B (π ∘ x) c).card := by
    rw [eq,n,fibre_size _ onto]
  rw [←eq,sum_image (card_image_iff.mp size)]

/-- In a fully covered regular row the two lists of physical sums are
permutations of the same fibre before and after the shifts. -/
theorem row_checksum (π : H →+ C) (onto : Function.Surjective π)
    (B : Finset V) (x : V → H) (one : Set.InjOn (π ∘ x) B) (f : V → π.ker) (c : C)
    (init : c∈regularRows π B x) (last : c∈fullRows π B (shifted π x f)) :
    ∑ a ∈ vertices B (π ∘ x) c, f a = 0 := by
  obtain ⟨full,n⟩ := mem_filter.mp init
  have first := sum_in_row π onto B (π ∘ x) x rfl c n full
  have second := sum_in_row π onto B (π ∘ x) (shifted π x f) (same_labels ..) c n last
  have z := second.trans first.symm
  simp only [shifted,sum_add_distrib] at z
  have zz : ∑ p ∈ pairs B (π ∘ x) c, ∑ a ∈ p,(f a : H)=0 := by
    exact add_left_cancel (z.trans (add_zero _).symm)
  apply Subtype.ext
  change π.ker.subtype (∑ a ∈ vertices B (π ∘ x) c,f a)=0
  rw [map_sum,vertices,sum_biUnion (pairwise_matching _ _ one _)]
  exact zz

variable [Fintype V]

def allSums (x : V → H) := univ.image x + univ.image x

/-- Removing labels and forbidding equal indices costs at most one
diagonal per index and one ordered pair per removed index and partner. -/
theorem deletion_cost (B : Finset V) (x : V → H) :
    (outputs B x)ᶜ.card ≤ (allSums x)ᶜ.card+Fintype.card V + Bᶜ.card*Fintype.card V := by
  classical
  let diag := univ.image (fun a => x a+x a)
  let other := (Bᶜ ×ˢ univ).image (fun ab : V×V => x ab.1+x ab.2)
  have loss : (outputs B x)ᶜ ⊆ ((allSums x)ᶜ ∪ diag) ∪ other := by
    intro y hy
    by_cases miss : y∉allSums x
    · exact mem_union_left _ (mem_union_left _ (mem_compl.mpr miss))
    push Not at miss
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp miss
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    by_cases same : i=j
    · subst j
      exact mem_union_left _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))
    by_cases hi : i∈B
    · by_cases hj : j∈B
      · exfalso
        apply mem_compl.mp hy
        exact mem_image.mpr ⟨{i,j},mem_powersetCard.mpr ⟨insert_subset hi (singleton_subset_iff.mpr hj),by simp [same]⟩,sum_pair same⟩
      · exact mem_union_right _ (mem_image.mpr ⟨(j,i),mem_product.mpr ⟨mem_compl.mpr hj,mem_univ _⟩,add_comm ..⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(i,j),mem_product.mpr ⟨mem_compl.mpr hi,mem_univ _⟩,rfl⟩)
  have d : diag.card ≤ Fintype.card V := by simpa [diag] using (card_image_le (s:=(univ : Finset V)) (f:=fun a => x a+x a))
  have o : other.card ≤ Bᶜ.card*Fintype.card V := by
    simpa [other] using (card_image_le (s:=Bᶜ ×ˢ univ) (f:=fun ab : V×V => x ab.1+x ab.2))
  exact (card_le_card loss).trans ((card_union_le ..).trans
    (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add_left d _)) o))

theorem checksum_failures (π : H →+ C) (onto : Function.Surjective π)
    (B : Finset V) (x : V → H) (one : Set.InjOn (π ∘ x) B) (f : V → π.ker) :
    ((regularRows π B x).filter fun c => ∑ a ∈ vertices B (π ∘ x) c,f a≠0).card ≤
      (allSums (shifted π x f))ᶜ.card+Fintype.card V + Bᶜ.card*Fintype.card V := by
  apply le_trans _ ((missing_rows π B (shifted π x f)).trans (deletion_cost B (shifted π x f)))
  apply card_le_card
  intro c hc
  obtain ⟨init,fail⟩ := mem_filter.mp hc
  exact mem_compl.mpr fun last => fail (row_checksum _ onto _ _ one _ _ init last)
#print axioms row_checksum
#print axioms deletion_cost
#print axioms checksum_failures
end Green33LiftRecovery
