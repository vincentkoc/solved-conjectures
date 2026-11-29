import Erdos478RetainedFactorialEdges

/-! # Inverse and negative images of retained factorial transitions -/
namespace Erdos478.RetainedFactorials

open Finset SignedProducts WeightedProducts
variable {p : ℕ} [Fact p.Prime]

theorem edge_signed {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) (closed : Closed p J)
    {x : ZMod p} (h : x∈Edges p J) :
    x∈signs (mixed p J) ∧ x⁻¹∈signs (mixed p J) := by
  have nz := (mem_filter.mp h).2.1
  let : NeZero x := ⟨nz⟩
  have neg := edge_mixed hp domain closed (edge_neg closed h)
  have pos := edge_mixed hp domain closed h
  have v := x.val_lt
  rw [ZMod.val_neg_of_ne_zero] at neg
  simp only [mem_signs]
  by_cases e : x.val%2=0
  · exact ⟨.inl (pos.1 e),.inr (by simpa using neg.2 (by omega))⟩
  · exact ⟨.inr (neg.1 (by omega)),.inl (pos.2 (by omega))⟩

theorem signed_edge_bound {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) (closed : Closed p J) :
    7*(Edges p J ∪ (Edges p J).image Inv.inv).card ≤ 4*(image p J).card^2+14 := by
  have inc : Edges p J ∪ (Edges p J).image Inv.inv ⊆ signs (mixed p J) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact (edge_signed hp domain closed h).1
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact (edge_signed hp domain closed hy).2
  have bound := signed_bound (reflected hp domain closed) (free hp domain)
  rw [image_union] at bound
  exact (Nat.mul_le_mul_left 7 (card_le_card inc)).trans bound

/-- Four separate witnesses per representative, obtained from its sign and reciprocal. -/
theorem separated_edges {J : Finset ℕ} (hp : p%2=1) (domain : J⊆range p) (closed : Closed p J)
    (A : Finset (ZMod p)) (edges : A⊆Edges p J) (asym : ∀ a∈A,-a∉A)
    (separate : ∀ a∈A,∀ b∈A,a*b≠1 ∧ a*b≠-1) :
    7*A.card ≤ (image p J).card^2 := by
  let T := signs A
  have szT : T.card=2*A.card := by
    have ds : Disjoint A (A.image Neg.neg) := by
      apply disjoint_left.mpr
      intro a ha hn
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hn
      exact asym b hb ha
    rw [show T=A∪A.image Neg.neg from rfl,card_union_of_disjoint ds,card_image_of_injective _ neg_injective]
    omega
  have signed_ne {x y : ZMod p} (hx : x∈T) (hy : y∈T) : x*y≠1 := by
    rcases mem_signs.mp hx with h|h <;> rcases mem_signs.mp hy with g|g
    · exact (separate _ h _ g).1
    · simpa using (separate _ h _ g).2
    · simpa using (separate _ h _ g).2
    · simpa using (separate _ h _ g).1
  have basic {x : ZMod p} (hx : x∈T) : x∈Edges p J := by
    rcases mem_signs.mp hx with h|h
    · exact edges h
    · simpa using edge_neg closed (edges h)
  have ds : Disjoint T (T.image Inv.inv) := by
    apply disjoint_left.mpr
    intro x hx hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    exact signed_ne hy hx (mul_inv_cancel₀ (mem_filter.mp (basic hy)).2.1)
  have good {x : ZMod p} (hx : x∈T) : x≠1 ∧ x≠-1 := by
    have h := signed_ne hx hx
    constructor <;> rintro rfl <;> simp at h
  have inc : T∪T.image Inv.inv ⊆ core (signs (mixed p J)) := by
    intro x hx
    rcases mem_union.mp hx with h|h
    · exact mem_sdiff.mpr ⟨(edge_signed hp domain closed (basic h)).1,by simpa using good h⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      exact mem_sdiff.mpr ⟨(edge_signed hp domain closed (basic hy)).2,by
        simp only [mem_insert,mem_singleton,not_or]
        exact ⟨fun e => (good hy).1 (by simpa using congrArg Inv.inv e),
          fun e => (good hy).2 (by simpa using congrArg Inv.inv e)⟩⟩
  have sz := card_le_card inc
  rw [card_union_of_disjoint ds,card_image_of_injective _ inv_injective,szT] at sz
  have b := signed_core_bound (reflected hp domain closed) (free hp domain)
  rw [image_union] at b
  change 7*(core (signs (mixed p J))).card ≤ _ at b
  omega

#print axioms edge_signed
#print axioms signed_edge_bound
#print axioms separated_edges
end Erdos478.RetainedFactorials
