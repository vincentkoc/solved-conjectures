import Erdos478SignedProductCertificates

/-! # Thirty-two certificates for each mixed product outside the two signs of one -/
namespace Erdos478.SignedProducts

open Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- The two neutral raw values encode the missing order of a signed-square pair. -/
def decode (c : Ticket K) : K :=
  if raw c = 1 ∨ raw c = -1 then (first c)^2 * raw c else raw c

theorem decode_ticket {x y : K} (h : ¬(x*y=1 ∨ x*y = -1)) (t : Slot × Slot) :
    decode (ticket x y t) = x*y := by simp [decode,raw_ticket,h]

omit [DecidableEq K] in
private theorem signed_sq (b : Bool) (x : K) : (signed b x)^2 = x^2 := by
  cases b <;> simp [signed]

theorem neutral_ticket {x y : K} (hx : x ≠ 0) (hy : y=x ∨ y = -x) (t : Slot × Slot) :
    (raw (ticket x y⁻¹ t) = 1 ∨ raw (ticket x y⁻¹ t) = -1) ∧
    decode (ticket x y⁻¹ t) = x*y := by
  have neutral : x*y⁻¹ = 1 ∨ x*y⁻¹ = -1 := by
    rcases hy with rfl|rfl <;> simp [hx]
  refine ⟨by simpa only [raw_ticket] using neutral,?_⟩
  rw [decode,raw_ticket,if_pos neutral,first_ticket,signed_sq]
  rcases hy with rfl|rfl <;> simp [hx,pow_two]

variable [Fintype K]

private def family (x y : K) := (univ : Finset (Slot × Slot)).image (ticket x y)

omit [Fintype K] in
private theorem family_card {x y : K} (hx : -x ≠ x) (hy : -y ≠ y) : (family x y).card = 16 := by
  rw [family,card_image_of_injective _ (ticket_injective hx hy)]
  decide

private theorem family_subset {E O : Finset K} (h : Reflected E O) {x y z : K}
    (m : (x∈E ∧ y∈O) ∨ (x∈O ∧ y∈E)) (d : ∀ t, decode (ticket x y t) = z) :
    family x y ⊆ (certificates E O).filter (fun c => decode c = z) := by
  intro c hc
  obtain ⟨t,_,rfl⟩ := mem_image.mp hc
  exact mem_filter.mpr ⟨h.ticket_mem m t,d t⟩

omit [Fintype K] in
private theorem family_disjoint {x y u v : K} (h : ∀ a b, ticket x y a ≠ ticket u v b) :
    Disjoint (family x y) (family u v) := by
  apply disjoint_left.mpr
  intro c hc hd
  obtain ⟨a,_,rfl⟩ := mem_image.mp hc
  obtain ⟨b,_,eq⟩ := mem_image.mp hd
  exact h a b eq.symm

theorem Reflected.fibre_bound {E O : Finset K} (h : Reflected E O) {x y : K}
    (he : x∈E) (ho : y∈O) (hx : -x ≠ x) (hy : -y ≠ y)
    (hz : ¬(x*y = 1 ∨ x*y = -1)) :
    32 ≤ ((certificates E O).filter (fun c => decode c = x*y)).card := by
  let T := (certificates E O).filter (fun c => decode c = x*y)
  have left : family x y ⊆ T := family_subset h (.inl ⟨he,ho⟩) (decode_ticket hz)
  have join (u v : K) (sz : (family u v).card = 16) (sub : family u v ⊆ T)
      (dis : Disjoint (family x y) (family u v)) : 32 ≤ T.card := by
    have le := card_le_card (union_subset left sub)
    rwa [card_union_of_disjoint dis,family_card hx hy,sz] at le
  by_cases diag : y=x ∨ y = -x
  · have nz : x ≠ 0 := by rintro rfl; simp at hx
    have hi : -y⁻¹ ≠ y⁻¹ := fun e => hy (by simpa using congrArg Inv.inv e)
    apply join x y⁻¹ (family_card hx hi)
      (family_subset h (.inl ⟨he,h.odd_mem ho⟩) (fun t => (neutral_ticket nz diag t).2))
    apply family_disjoint
    intro a b eq
    have ne := (neutral_ticket nz diag b).1
    rw [← eq,raw_ticket] at ne
    exact hz ne
  · have nh : ¬(y*x=1 ∨ y*x = -1) := by simpa only [mul_comm y x] using hz
    apply join y x (family_card hy hx)
      (family_subset h (.inr ⟨ho,he⟩) (fun t => (decode_ticket nh t).trans (mul_comm y x)))
    exact family_disjoint (swapped_ne (fun e => diag (.inl e)) (fun e => diag (.inr e)))

#print axioms decode_ticket
#print axioms neutral_ticket
#print axioms Reflected.fibre_bound
end Erdos478.SignedProducts
