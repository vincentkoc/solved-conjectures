import Green33CosetDifferenceMixing
import Green33DifferenceSweep

/-! An alternative translate covering all holes in a projected coset
sumset pays for its boundary in every sufficiently long direction. -/
namespace Green33DifferenceMixing
open Finset Green33Primitive
open scoped Pointwise Classical
variable {G H K:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
    [AddCommGroup H] [Fintype H] [DecidableEq H] [AddCommGroup K] [Fintype K] [DecidableEq K]

private theorem boundary_le_inter (X Y:Finset K) (d:K) (cover:Y∪(d +ᵥ X)=univ) :
    boundary X d≤(X∩Y).card := by
  have rev:((d +ᵥ X)\X).card≤(X\(d +ᵥ X)).card:=
    card_sdiff_le_card_sdiff_iff.mpr (card_vadd_finset d X).le
  apply rev.trans (card_le_card ?_)
  intro x hx
  obtain ⟨inX,absent⟩:=mem_sdiff.mp hx
  have all:x∈Y∪(d +ᵥ X):=cover ▸ mem_univ _
  exact mem_inter.mpr ⟨inX,(mem_union.mp all).resolve_right absent⟩

theorem two_cover_overlap (X Y:Finset K) (d:K) (L:ℕ)
    (mix:X+(segment d (L+1)-segment d (L+1))=univ) (cover:Y∪(d +ᵥ X)=univ) :
    Fintype.card K≤X.card+2*L*(X∩Y).card := by
  have spill:=card_le_card (segment_difference_cover X d L)
  rw [mix,card_vadd_finset,card_univ] at spill
  calc
    _≤(sweep X d (2*L)).card:=spill
    _≤_:=sweep_card X d _
    _≤_:=Nat.add_le_add_left (Nat.mul_le_mul_left _ (boundary_le_inter X Y d cover)) _

/-- For an arbitrary translate t+X, inspect the difference between
its shift and the shift used for full coverage. -/
theorem translated_overlap (X Y:Finset K) (t d:K) (L:ℕ)
    (mix:X+(segment d (L+1)-segment d (L+1))=univ) (cover:Y∪((d+t) +ᵥ X)=univ) :
    Fintype.card K≤X.card+2*L*((t +ᵥ X)∩Y).card := by
  have cap:(t +ᵥ X)+(segment d (L+1)-segment d (L+1))=univ:=by
    rw [←singleton_add,add_assoc,mix,singleton_add];simp
  have h:=two_cover_overlap (t +ᵥ X) Y d L cap (by simpa only [←add_vadd] using cover)
  simpa only [card_vadd_finset] using h

/-- For two projected cosets, the mask size needed in the overlap
bound is controlled by the global basis deficit. -/
theorem projected_large_order_overlap (D:Finset G) (full:D+D=univ) (B:ℕ)
    (budget:D.card^2+2*D.card≤2*Fintype.card G+B)
    (f g:H→+G) (inj:Function.Injective f) (jnj:Function.Injective g) (c e:G)
    (π σ:H→+K) (onto:Function.Surjective π) (surj:Function.Surjective σ)
    (d t:K) (L:ℕ) (long:L+1≤addOrderOf d)
    (size:B*Fintype.card K<(cosetLayer f c D).card*(cosetLayer g e D).card*(L+1)+B*(L+1))
    (Y:Finset K)
    (cover:Y∪((d+t) +ᵥ ((cosetLayer f c D).image π-(cosetLayer g e D).image σ))=univ) :
    let X:=(cosetLayer f c D).image π-(cosetLayer g e D).image σ
    Fintype.card K≤X.card+2*L*((t +ᵥ X)∩Y).card := by
  apply translated_overlap _ _ t d L _ cover
  apply all_translates D full B budget f g inj jnj c e π σ onto surj
  rwa [segment_card d _ long]

#print axioms two_cover_overlap
#print axioms translated_overlap
#print axioms projected_large_order_overlap
end Green33DifferenceMixing
