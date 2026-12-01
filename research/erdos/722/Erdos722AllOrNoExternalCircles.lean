import Erdos722TenTestProjectiveCharts
import Erdos722ThreeCommonDirections

/-! For a map passing the nine tests the complete acceptance profile is
the design or exactly the pencil. All 48 off-pole circles agree. -/
namespace Erdos722.OffPencil
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2] (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem pencil_acceptance_dichotomy (order : Fintype.card E=4) (a : GL (Fin 2) K) (o v w : K)
    (basis : Function.Bijective (point E o v w)) (u : OnePoint K ↪ OnePoint L)
    (pass : ∀ B∈gridAt E a o v w,B.map u∈design F) :
    let good := (design E).filter (fun B ↦ B.map u∈design F)
    (good=design E ∧ good.card=68) ∨ (good=poleBlocks E (a • ∞) ∧ good.card=20) := by
  have sk : Fintype.card K=16 := by
    rw [←Fintype.card_congr (Equiv.ofBijective _ basis),Fintype.card_prod,order]
  have ord : Fintype.card (OnePoint K)=4^2+1 := Fintype.card_option.trans (congrArg (·+1) sk)
  have st := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  rw [order] at st
  obtain ⟨all,atPole,_⟩ := quadratic_design_counts (q:=4) (by decide) ord (design E) st (a • ∞)
  let good := (design E).filter (fun B ↦ B.map u∈design F)
  change (good=design E ∧ good.card=68) ∨ (good=poleBlocks E (a • ∞) ∧ good.card=20)
  by_cases global : ∀ B∈design E,B.map u∈design F
  · have eq : good=design E := filter_true_of_mem global
    exact Or.inl ⟨eq,eq ▸ all⟩
  · have pencil := (pointed_grid_iff E F order a o v w basis u).mp pass
    have eq : good=poleBlocks E (a • ∞) := by
      ext B
      simp only [good,poleBlocks,mem_filter]
      refine and_congr_right fun hb ↦ ⟨fun acc ↦ ?_,pencil B hb⟩
      by_contra fin
      apply global
      apply (ten_test_chart_iff E F order a o v w basis B hb fin u).mp
      intro C hc
      exact (mem_insert.mp hc).elim (fun h ↦ h ▸ acc) (pass C)
    exact Or.inr ⟨eq,eq ▸ atPole⟩

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.pencil_acceptance_dichotomy
