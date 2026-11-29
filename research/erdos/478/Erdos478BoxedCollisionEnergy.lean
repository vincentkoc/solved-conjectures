import Erdos478EndpointWitnessCover
import Erdos478WindowEnergyValuation

/-! A rectangular partition of collision endpoints controls the full collision energy. -/
namespace Erdos478.EndpointSpacing
open Finset PrimeSpacing WindowAverage
open scoped Classical
noncomputable section

private def box (a r : ℕ) (x : ℕ×ℕ) := ((x.1-a)/r,(x.1+x.2-a)/r)

private theorem near_of_quotient {a i j r : ℕ} (hr : 0<r) (ai : a ≤ i) (aj : a ≤ j)
    (eq : (i-a)/r=(j-a)/r) : i ≤ j+r ∧ j ≤ i+r := by
  have h₁ := Nat.mod_lt (i-a) hr
  have h₂ := Nat.mod_lt (j-a) hr
  have e₁ := Nat.div_add_mod (i-a) r
  have e₂ := Nat.div_add_mod (j-a) r
  rw [eq] at e₁
  omega

theorem boxed_collisions {p a H h r : ℕ} (hr : 0<r) (span : H ≤ h) (F : Finset (ℕ×ℕ))
    (valid : ∀ x∈F, Collision p x.1 x.2 ∧ a ≤ x.1 ∧ x.1+x.2 ≤ a+H) :
    F.card  ≤  (H/r+1)^2+closeMass p h r := by
  let bins := range (H/r+1)
  have boxes : F.image (box a r)⊆bins ×ˢ bins := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    obtain ⟨_,lo,hi⟩ := valid _ hx
    apply mem_product.mpr
    constructor
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.1-a ≤ H)))
    · exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : x.1+x.2-a ≤ H)))
  have cnt : (F.image (box a r)).card ≤ (H/r+1)^2 := by
    simpa only [bins,card_product,card_range,pow_two] using card_le_card boxes
  have hit (x y : ℕ×ℕ) (hx : x∈F) (hy : y∈F) (ne : x≠y) (eq : box a r x=box a r y)
      (ord : x.1 ≤ y.1) : ∃ w : CloseWitness p h r,lastCollision w=y := by
    have xok := valid _ hx
    have yok := valid _ hy
    obtain ⟨first,last⟩ := Prod.mk.inj eq
    have s := near_of_quotient hr xok.2.1 yok.2.1 first
    have e := near_of_quotient hr (by omega : a ≤ x.1+x.2) (by omega : a ≤ y.1+y.2) last
    exact pair_witness xok.1 yok.1 ne ord (by omega) (by omega) s.2 e.1 e.2
  have cover := cell_cover F (box a r) (@lastCollision p h r) (by
    intro x hx y hy ne eq
    rcases le_total x.1 y.1 with hxy|hyx
    · exact Or.inr (hit x y hx hy ne eq hxy)
    · exact Or.inl (hit y x hy hx ne.symm eq.symm hyx))
  rw [witness_count] at cover
  exact cover.trans (Nat.add_le_add_right cnt _)

#print axioms boxed_collisions
end
end Erdos478.EndpointSpacing
