import Green51MinimalHorizontalCircuits
import Green51ProjectedTraceFibres

/-! # Counting the span of independent solutions in two trace fibres -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51RepairCapacity

variable {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

noncomputable def pairedFibres [Fintype V] (L : V →ₗ[F] W) (w : W) : Finset V :=
  univ.filter (fun v => L v=0 ∨ L v=w)

theorem coordinate_separation {ι : Type*} (x : ι → V)
    (delta : ∀ i : ι,∃ l : V →ₗ[F] F,∀ j,l (x j)=if j=i then 1 else 0) : LinearIndependent F x := by
  classical
  apply linearIndependent_iff'.mpr
  intro S a rel i hi
  obtain ⟨l,hl⟩ := delta i
  have z := congrArg l rel
  simpa [map_sum,hl,hi] using z

theorem paired_fibre_capacity [Fintype V] {r : ℕ} (L : V →ₗ[F] W) (w : W)
    (x : Fin r → V) (ind : LinearIndependent F x) (same : ∀ i,L (x i)=w) :
    2^r ≤ (pairedFibres L w).card := by
  classical
  let B := Fintype.linearCombination F x
  have inj : Function.Injective B := linearIndependent_iff_injective_fintypeLinearCombination.mp ind
  have sub : univ.image B ⊆ pairedFibres L w := by
    intro v hv
    obtain ⟨u,_,rfl⟩ := mem_image.mp hv
    have image_eq : L (B u)=(∑ i,u i) • w := by
      simp [B,Fintype.linearCombination_apply,map_sum,same,Finset.sum_smul]
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) (∑ i,u i) with z|o
    · left;simpa only [z,zero_smul] using image_eq
    · right;simpa only [o,one_smul] using image_eq
  simpa only [card_image_of_injective _ inj,card_univ,Fintype.card_fun,ZMod.card,Fintype.card_fin] using card_le_card sub

end Green51RepairCapacity

#print axioms Green51RepairCapacity.pairedFibres
#print axioms Green51RepairCapacity.coordinate_separation
#print axioms Green51RepairCapacity.paired_fibre_capacity
