import Green51SingleCircuitOmissionBounds
import Green51CriticalProjectedIndependence

/-! # Repeated abscissas and minimal circuits of surviving labels -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions Green51LabelledCoverPaths
open Green51PowerOrbitOptima
open scoped Classical BigOperators

namespace Green51AdaptiveShearRepair

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def verticalCollision (S : Finset (K×K)) : Prop :=
  ∃ p∈S,∃ t∈S,p.1=t.1 ∧ p≠t

theorem three_le_relation (C : Finset K) (ne : C.Nonempty) (zero : (∑ s∈C,s)=0) (nz : (0:K)∉C) :
    3≤C.card := by
  by_contra! small
  have pos := card_pos.mpr ne
  have cases : C.card=1 ∨ C.card=2 := by omega
  rcases cases with h|h
  · obtain ⟨a,rfl⟩ := card_eq_one.mp h
    simp only [sum_singleton] at zero
    exact nz (by simp [zero])
  · obtain ⟨a,b,ab,rfl⟩ := card_eq_two.mp h
    have eq : a+b=0 := by simpa [ab] using zero
    exact ab ((add_eq_zero_iff_eq_neg.mp eq).trans (ZModModule.neg_eq_self b))

theorem weak_witness (H : Finset K) (nz : (0:K)∉H) (S : Finset (K×K))
    (weak : weakProjection H univ S) :
    verticalCollision S ∨ ∃ k∈range H.card,circuitAt H (k+3) S := by
  classical
  by_cases dup : verticalCollision S
  · exact Or.inl dup
  apply Or.inr
  obtain ⟨r,_,x,mem,live⟩ := weak
  obtain ⟨draw,low⟩ := mem_filter.mp mem
  obtain ⟨ins,inj⟩ := (distinct_draws_mem _ _).mp draw
  let s := Prod.fst ∘ x
  have sx (i : Fin r) : x i∈S := live ((tuple_mem _ _).mpr ⟨i,rfl⟩)
  have unique : Function.Injective s := by
    intro i j eq
    apply inj
    by_contra bad
    exact dup ⟨x i,sx i,x j,sx j,eq,bad⟩
  have dep : ¬ LinearIndependent F s := by
    intro ind
    have full : tupleRank s=r := by simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card ind
    exact (Nat.ne_of_lt low) full
  have fail := mt (binary_independence s).mpr dep
  push_neg at fail
  obtain ⟨T,zero,nonempty⟩ := fail
  let U := T.image s
  have zu : (∑ y∈U,y)=0 := by simpa only [U,sum_image (fun _ _ _ _ e => unique e)] using zero
  obtain ⟨C,sub,hC⟩ := minimal_circuit U (nonempty.image s) zu
  have inside : C ⊆ H := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp (sub ha)
    exact (mem_product.mp (ins i)).1
  have least := three_le_relation C hC.1 hC.2.1 (fun h => nz (inside h))
  have bound := card_le_card inside
  let k := C.card-3
  have len : k+3=C.card := Nat.sub_add_cancel least
  refine ⟨k,mem_range.mpr (by dsimp only [k];omega),C,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨inside,len.symm⟩,hC.2.1⟩,hC,?_⟩
  intro a ha
  obtain ⟨i,_,rfl⟩ := mem_image.mp (sub ha)
  exact mem_image.mpr ⟨x i,sx i,rfl⟩

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.verticalCollision
#print axioms Green51AdaptiveShearRepair.three_le_relation
#print axioms Green51AdaptiveShearRepair.weak_witness
