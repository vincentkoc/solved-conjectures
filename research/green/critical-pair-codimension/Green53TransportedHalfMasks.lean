import Green53BinaryGraphMasks
import Green53PairedMaskExtension

/-! # Spanning graph masks in binary quotient coordinates -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53CriticalPairCodimension
open scoped Classical
local notation "F" => ZMod 2
variable {X V W : Type*} [Fintype X] [AddCommGroup X] [Module F X]
    [Fintype V] [AddCommGroup V] [Module F V] [Fintype W] [AddCommGroup W] [Module F W]

theorem image_overlap (e : V≃ₗ[F] W) (S : Finset V) (u : W) :
    overlap_count (S.map e.toEquiv.toEmbedding) u=overlap_count S (e.symm u) := by
  classical
  have mem (y : W) : y∈S.map e.toEquiv.toEmbedding ↔ e.symm y∈S := by
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      simpa using hx
    · intro h
      exact mem_map.mpr ⟨e.symm y,h,e.apply_symm_apply _⟩
  unfold overlap_count
  apply card_bij' (fun y _ => e.symm y) (fun x _ => e x)
  · intro y hy
    simp only [mem_filter,mem_univ,true_and] at hy ⊢
    exact ⟨(mem y).mp hy.1,by simpa using (mem _).mp hy.2⟩
  · intro x hx
    simp only [mem_filter,mem_univ,true_and] at hx ⊢
    exact ⟨(mem _).mpr (by simpa using hx.1),(mem _).mpr (by simpa using hx.2)⟩
  · simp
  · simp

theorem mapped_graph_data (e : (X×F)≃ₗ[F] W) (q : X→F) (z : q 0=0)
    (bad : ∃ a b,q (a+b)≠q a+q b) :
    let S := (graph_mask q).map e.toEquiv.toEmbedding
    2*S.card=Fintype.card W ∧ 0∈S ∧
      (∀ ⦃x⦄,x∈S → ∀ y∈S,x+y≠e (0,1)) ∧
      ∃ g : Fin (Fintype.card X)→W,(∀ j,g j∈S) ∧ Function.Surjective (combine g) := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [card_map,graph_size,←Fintype.card_congr e.toEquiv,Fintype.card_prod,ZMod.card,Nat.mul_comm]
  · exact mem_map.mpr ⟨0,(graph_mem _ _).mpr z.symm,e.map_zero⟩
  · intro x hx y hy
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hy
    exact fun eqn => graph_escape q ha hb (e.injective ((e.map_add a b).trans eqn))
  · obtain ⟨g,inside,onto⟩ := graph_generators q bad
    refine ⟨e ∘ g,fun j => mem_map.mpr ⟨g j,inside j,rfl⟩,?_⟩
    intro y
    obtain ⟨r,hr⟩ := onto (e.symm y)
    refine ⟨r,?_⟩
    rw [combine_apply] at hr ⊢
    change (∑ i,r i • e (g i))=y
    rw [show (∑ i,r i • e (g i))=e (∑ i,r i • g i) by simp]
    exact (congrArg e hr).trans (e.apply_symm_apply _)

theorem paired_graphs (e : (X×F)≃ₗ[F] W) {q t : X→F} (ok : complementary q t)
    {u : W} (ne : u≠0) :
    2*(overlap_count ((graph_mask q).map e.toEquiv.toEmbedding) u+
       overlap_count ((graph_mask t).map e.toEquiv.toEmbedding) u)≤Fintype.card W := by
  rw [image_overlap,image_overlap,←Fintype.card_congr e.toEquiv,Fintype.card_prod,ZMod.card]
  have nz0 : e.symm u≠0 := e.symm.map_ne_zero_iff.mpr ne
  generalize hh : e.symm u=v at nz0 ⊢
  obtain ⟨b,a⟩ := v
  rw [graph_overlap,graph_overlap]
  by_cases nz : b=0
  · subst b
    by_cases az : a=0
    · subst a
      exact False.elim (nz0 rfl)
    · have empty (f : X→F) : derivative_count f 0 a=0 := by
        simp [derivative_count,ZModModule.add_self,Ne.symm az]
      simp [empty]
  · rw [ok b nz a,Nat.mul_comm]

end Green53CriticalPairCodimension

#print axioms Green53CriticalPairCodimension.image_overlap
#print axioms Green53CriticalPairCodimension.mapped_graph_data
#print axioms Green53CriticalPairCodimension.paired_graphs
