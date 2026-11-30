import Erdos722RegularWitnessMass
import Erdos722OrbitObstacleDegrees

/-! A finite certificate for a regular packing avoiding prescribed block images.
The local image exclusions and the self-collisions share the same permutation. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv CyclicPacking RegularPacking CriticalOrbitPacking HigherRegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem resilient_label (D F : Finset (Finset G)) {r k d e : ℕ} {η : ℝ}
    (u : ∀ A∈D,A.card=k) (f : ∀ B∈F,B.card=k)
    (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    (two : 2≤k) (rk : r≤k) (room : 2*k≤Fintype.card G)
    (dD : ∀ x,degreeAt D x≤d) (dF : ∀ x,degreeAt F x≤e)
    (small : 2/((Fintype.card G).choose k:ℝ)<1)
    (charge : ((2*k)*d*F.card+D.card*((2*k)*e):ℕ)*(2/((Fintype.card G).choose k:ℝ))≤η)
    (half : η≤1/2) (slack : failureEnvelope (Fintype.card G) r k<1-η) :
    ∃ σ : Perm G,(∀ A∈D,A.map σ.toEmbedding∉F) ∧
      ∀ g : G,g≠1 → ∀ A∈D,∀ B∈D,¬translateMatch A B (Equiv.mulRight g) σ := by
  let P := source D F
  let Q := target D F
  let J := directions G × collisionIndex D r
  let A : J → Mark G := fun z => collisionSource D r z.2
  let R : J → Mark G → Prop := fun z => regularMatch z.1.val
  have same (i : imagePairs D F) : profile (P i)=profile (Q i) := by
    obtain ⟨hd,hf⟩ := mem_product.mp i.property
    simp [P,Q,source,target,profile,twin,u _ hd,f _ hf]
  have low (i : imagePairs D F) : 2*cost (P i)<1 := by
    change 2*cost (twin i.val.1)<1
    rw [twin_cost (u _ (mem_product.mp i.property).1),←div_eq_mul_inv]
    exact small
  have load (i : imagePairs D F) : (∑ j∈near P Q i,2*cost (P j))≤1/2 := by
    obtain ⟨hd,hf⟩ := mem_product.mp i.property
    have h : k≤2*k := by omega
    exact (neighbour_charge D F (P i) (Q i) u dD dF
      (by simpa [P,source,support,twin,u _ hd] using h)
      (by simpa [Q,target,support,twin,f _ hf] using h)).trans (charge.trans half)
  have adj (j : J) (b : Mark G) (sh : profile (A j)=profile b) (_ : R j b) :
      (∑ i∈neighbours P Q (A j) b,2*cost (P i))≤η := by
    obtain ⟨c,d⟩ := collision_shape u j.2
    have s₁ : (A j).1.card=k := c
    have s₂ : (A j).2.card=k := d
    have hs : (A j).1.card=b.1.card ∧ (A j).2.card=b.2.card ∧
        ((A j).2∩(A j).1).card=(b.2∩b.1).card := by simpa [profile] using sh
    apply (neighbour_charge D F (A j) b u dD dF _ _).trans charge
    · exact (card_union_le ..).trans (by rw [s₁,s₂];omega)
    · exact (card_union_le ..).trans (by rw [←hs.1,←hs.2.1,s₁,s₂];omega)
  have budget : (∑ j,((testLabels (A j) (R j)).card:ℝ))<(Fintype.card (Perm G):ℝ)*(1-η) := by
    rw [Fintype.card_perm]
    exact (witness_total D u thin two rk room).trans_lt
      (mul_lt_mul_of_pos_left slack (by exact_mod_cast Nat.factorial_pos _))
  obtain ⟨σ,cross,clear⟩ := avoid_mark_tests P Q A R same low load (by linarith : η<1) adj budget
  refine ⟨σ,?_,no_regular_match D thin σ clear⟩
  intro U hU hit
  exact cross ⟨(U,U.map σ.toEmbedding),mem_product.mpr ⟨hU,hit⟩⟩ rfl

#print axioms resilient_label
end
end Erdos722.ResilientOrbits
