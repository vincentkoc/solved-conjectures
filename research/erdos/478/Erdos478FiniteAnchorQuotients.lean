import Erdos478QuotientDeterminantHeights

/-! # The finite set of rational quotient labels at bounded denominator and span -/
namespace Erdos478.AnchorQuotients
open Finset
open scoped Classical
noncomputable section

private def valid (ℓ v : ℕ) (z : ℕ×ℕ×ℕ) : Prop :=
  0<z.1 ∧ 0<z.2.1 ∧ 0<z.2.2 ∧ z.2.1.Coprime z.1 ∧ z.1.factorization ℓ=v

private def triples (ℓ v Q H : ℕ) : Finset (ℕ×ℕ×ℕ) :=
  ((Icc 1 Q) ×ˢ ((Icc 1 (Q*H)) ×ˢ Icc 1 H)).filter (valid ℓ v)

private def unpack {ℓ v : ℕ} (z : ℕ×ℕ×ℕ) (h : valid ℓ v z) : Forward ℓ v :=
  ⟨z.1,z.2.1,z.2.2,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

def forwards (ℓ v Q H : ℕ) : Finset (Forward ℓ v) :=
  (triples ℓ v Q H).attach.image (fun z => unpack z.val (mem_filter.mp z.prop).2)

theorem mem_forwards {ℓ v Q H : ℕ} {a : Forward ℓ v} : a∈forwards ℓ v Q H ↔ a.Fits Q H := by
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_image.mp h
    obtain ⟨q,rest⟩ := mem_product.mp (mem_filter.mp z.prop).1
    obtain ⟨x,g⟩ := mem_product.mp rest
    exact ⟨(mem_Icc.mp q).2,(mem_Icc.mp x).2,(mem_Icc.mp g).2⟩
  · rintro ⟨q,x,g⟩
    let z : ℕ×ℕ×ℕ := ⟨a.q,a.x,a.h⟩
    have m : z∈triples ℓ v Q H := mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨a.base_pos,q⟩,
      mem_product.mpr ⟨mem_Icc.mpr ⟨a.start_pos,x⟩,mem_Icc.mpr ⟨a.gap_pos,g⟩⟩⟩,
      a.base_pos,a.start_pos,a.gap_pos,a.reduced,a.valuation⟩
    exact mem_image.mpr ⟨⟨z,m⟩,mem_attach ..,rfl⟩

theorem forwards_card (ℓ v Q H : ℕ) : (forwards ℓ v Q H).card≤Q^2*H^2 := by
  apply card_image_le.trans
  rw [card_attach]
  apply (card_filter_le ..).trans
  simp only [card_product,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

def labels (ℓ v Q H : ℕ) : Finset (Label ℓ v) :=
  insert .one (((forwards ℓ v Q H).image .forward) ∪ ((forwards ℓ v Q H).image .backward))

theorem mem_labels {ℓ v Q H : ℕ} {a : Label ℓ v} : a∈labels ℓ v Q H ↔ a.Fits Q H := by
  cases a <;> simp [labels,Label.Fits,mem_forwards]

theorem labels_card (ℓ v Q H : ℕ) : (labels ℓ v Q H).card≤1+2*(Q^2*H^2) := by
  have n := forwards_card ℓ v Q H
  let f := forwards ℓ v Q H
  have sz : (f.image Label.forward ∪ f.image Label.backward).card≤f.card+f.card :=
    (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)
  have step := card_insert_le (Label.one : Label ℓ v) (f.image Label.forward ∪ f.image Label.backward)
  change (insert Label.one (f.image Label.forward ∪ f.image Label.backward)).card≤_
  change f.card≤_ at n
  omega

def pairs (ℓ v Q H : ℕ) : Finset (Label ℓ v × Label ℓ v) :=
  ((labels ℓ v Q H) ×ˢ (labels ℓ v Q H)).filter (fun z => Label.det z.1 z.2≠0)

theorem pairs_card (ℓ v Q H : ℕ) : (pairs ℓ v Q H).card≤(1+2*(Q^2*H^2))^2 := by
  apply (card_filter_le ..).trans
  simpa only [card_product,pow_two] using (Nat.mul_le_mul (labels_card ℓ v Q H) (labels_card ℓ v Q H))

theorem mem_pairs {ℓ v Q H : ℕ} {a b : Label ℓ v} : (a,b)∈pairs ℓ v Q H ↔
    a.Fits Q H ∧ b.Fits Q H ∧ Label.det a b≠0 := by simp [pairs,mem_labels,and_assoc]

#print axioms mem_labels
#print axioms labels_card
#print axioms pairs_card
end
end Erdos478.AnchorQuotients
