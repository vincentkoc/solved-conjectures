import Green51SparseFlatFamilies

/-! # Repeated pair sums and four distinct labels -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical Pointwise

noncomputable def ties {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (g : α → β) : Finset (α × α) :=
  (A ×ˢ A).filter fun p => p.1 ≠ p.2 ∧ g p.1 = g p.2

theorem image_loss {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (g : α → β) :
    A.card ≤ (A.image g).card + (ties A g).card := by
  classical
  let R := ties A g
  let bad := R.image Prod.fst
  let good := A \ bad
  have sub : bad ⊆ A := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp hp).1).1
  have inj : Set.InjOn g good := by
    intro x hx y hy eq
    by_contra ne
    have hit : (x,y) ∈ R := mem_filter.mpr
      ⟨mem_product.mpr ⟨(mem_sdiff.mp hx).1,(mem_sdiff.mp hy).1⟩,ne,eq⟩
    exact (mem_sdiff.mp hx).2 (mem_image.mpr ⟨(x,y),hit,rfl⟩)
  have h1 : good.card ≤ (A.image g).card := (card_image_of_injOn inj).symm.le.trans
    (card_le_card (image_subset_image sdiff_subset))
  have h2 : bad.card ≤ R.card := card_image_le
  simpa only [good,card_sdiff_add_card_eq_card sub] using Nat.add_le_add h1 h2

variable {V : Type*} [AddCommGroup V] [DecidableEq V]

theorem double_loss (S : Finset V) : S.card.choose 2 ≤ (S+S).card +
    (ties (S.powersetCard 2) (fun e => ∑ x ∈ e, x)).card := by
  let g := fun e : Finset V => ∑ x ∈ e, x
  have incl : (S.powersetCard 2).image g ⊆ S+S := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    obtain ⟨sub,sz⟩ := mem_powersetCard.mp he
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp sz
    simpa [g, ne] using add_mem_add (sub (by simp : a ∈ ({a,b}:Finset V))) (sub (by simp : b ∈ ({a,b}:Finset V)))
  have h := (image_loss (S.powersetCard 2) g).trans (Nat.add_le_add_right (card_le_card incl) _)
  simpa [g] using h

theorem four_labels {S : Finset V} {p : Finset V × Finset V}
    (hp : p ∈ ties (S.powersetCard 2) (fun e => ∑ x ∈ e, x)) : (p.1 ∪ p.2).card = 4 := by
  obtain ⟨⟨hp1,hp2⟩,ne,eq⟩ := (and_congr_left (fun _ => mem_product)).mp (mem_filter.mp hp)
  have s1 := (mem_powersetCard.mp hp1).2
  have s2 := (mem_powersetCard.mp hp2).2
  have dis : Disjoint p.1 p.2 := by
    by_contra nd
    obtain ⟨v,h1,h2⟩ := not_disjoint_iff.mp nd
    apply ne
    change (∑ x ∈ p.1, x) = (∑ x ∈ p.2, x) at eq
    exact (edge_at s1 h1).trans ((congrArg (fun z => ({v,z-v} : Finset V)) eq).trans (edge_at s2 h2).symm)
  rw [card_union_of_disjoint dis,s1,s2]

theorem possible_ties [Fintype V] :
    (ties ((univ : Finset V).powersetCard 2) (fun e => ∑ x ∈ e, x)).card ≤ Fintype.card V ^ 3 := by
  let M := fun p : V × V × V => (({p.1,p.2.1}:Finset V),({p.2.2,p.1+p.2.1-p.2.2}:Finset V))
  have sub : ties ((univ : Finset V).powersetCard 2) (fun e => ∑ x ∈ e, x) ⊆ univ.image M := by
    rintro ⟨e,f⟩ hp
    obtain ⟨mem,_,eq⟩ := mem_filter.mp hp
    obtain ⟨he,hf⟩ := mem_product.mp mem
    obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp he).2
    obtain ⟨c,cf⟩ := card_pos.mp (show 0 < f.card by rw [(mem_powersetCard.mp hf).2];decide)
    have sum : a+b = ∑ x ∈ f, x := by simpa [ne] using eq
    refine mem_image.mpr ⟨(a,b,c),mem_univ _,Prod.ext rfl ?_⟩
    change ({c,a+b-c} : Finset V) = f
    rw [sum]
    exact (edge_at (mem_powersetCard.mp hf).2 cf).symm
  exact (card_le_card sub).trans (card_image_le.trans (by simp [pow_succ,Nat.mul_assoc]))

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.ties
#print axioms Green51SparseFlatMatchings.image_loss
#print axioms Green51SparseFlatMatchings.double_loss
#print axioms Green51SparseFlatMatchings.four_labels
#print axioms Green51SparseFlatMatchings.possible_ties
