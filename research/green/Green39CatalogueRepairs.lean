import Green39CatalogueTails

/-! # Extra centres chosen after seeing the sample and its affine images -/

open Finset Real Green39SampledCentreMaps Green39CatalogueTails
open Green39SliceExtensions Green39IndependentSliceProbability Filter Topology
open scoped Pointwise Classical

namespace Green39CatalogueRepairs

variable {G : Type*} [Fintype G] [AddCommGroup G] {c : ℕ}

theorem finite_repair (A T D : Finset G) :
    (A+T)ᶜ.card ≤ (A+(T∪D))ᶜ.card + A.card*D.card := by
  classical
  have contain : (A+T)ᶜ ⊆ (A+(T∪D))ᶜ ∪ (A+D) := by
    intro x hx
    by_cases hit : x ∈ A+(T∪D)
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hit
      rcases mem_union.mp hb with old|new
      · exact False.elim (mem_compl.mp hx (mem_add.mpr ⟨a,ha,b,old,rfl⟩))
      · exact mem_union_right _ (mem_add.mpr ⟨a,ha,b,new,rfl⟩)
    · exact mem_union_left _ (mem_compl.mpr hit)
  exact (card_le_card contain).trans ((card_union_le _ _).trans (Nat.add_le_add_left (card_add_le ..) _))

noncomputable def repairEvent {ι : Type*} (I : Finset ι) (maps : ι → Fin c → G ≃ G)
    (r : ℕ) (floor : ℝ) (A : Finset G) : Prop :=
  ∃ i ∈ I, ∃ D : Finset G, D.card ≤ r ∧ (((A+(images (maps i) A∪D))ᶜ.card):ℝ) ≤ floor

theorem compare {ι : Type*} (I : Finset ι) (maps : ι → Fin c → G ≃ G) (r k : ℕ) (floor : ℝ) :
    chance (repairEvent I maps r floor) k ≤
      chance (fun A => ∃ i ∈ I, holes (maps i) A ≤ floor + k*r) k := by
  classical
  unfold chance
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro A hA
  simp only [good,mem_filter] at hA ⊢
  obtain ⟨hA,i,hi,D,size,bad⟩ := hA
  refine ⟨hA,i,hi,?_⟩
  have ac := (mem_powersetCard.mp hA).2
  have bound := (finite_repair A (images (maps i) A) D).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ size) _)
  rw [ac] at bound
  change (((A+images (maps i) A)ᶜ.card):ℝ) ≤ _
  have b : (((A+images (maps i) A)ᶜ.card):ℝ) ≤ (((A+(images (maps i) A∪D))ᶜ.card):ℝ)+k*r := by exact_mod_cast bound
  linarith only [bad,b]

#print axioms finite_repair
#print axioms compare

end Green39CatalogueRepairs
