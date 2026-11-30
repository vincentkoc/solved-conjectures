import Green51IndependentCircuitTraces

/-! # Shattered marker sets and almost-disjoint minimum odd circuits -/

open scoped Pointwise

open Finset Green51CircuitTrades Green53ParityThreshold Green51GirthFrame
open scoped Classical BigOperators
namespace Green51CircuitSwitches

variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]

def Shatters (D M : Finset G) := ∀ P ⊆ M, ∃ R ∈ shortestFamily D,R ∩ M = P

theorem shatter_markers {D : Finset G} (w : SwitchWitness D) :
    Shatters D (w.rows.map (Function.Embedding.subtype _)) := by
  classical
  let v : (↑D : Type _) ↪ G := Function.Embedding.subtype _
  intro P sub
  let Q := w.rows.filter (fun i => v i ∈ P)
  obtain ⟨R,fit,act⟩ := w.realizes Q (filter_subset _ _)
  refine ⟨R,fit,?_⟩
  ext x
  by_cases xm : x ∈ w.rows.map v
  · obtain ⟨i,iy,rfl⟩ := mem_map.mp xm
    have read := (act i iy).2 i.val (w.marked i iy)
    have eq : i ∈ Q ↔ v i ∈ P := by simp [Q,iy]
    exact ⟨fun h => eq.mp (read.mp (mem_inter.mp h).1),fun h => mem_inter.mpr ⟨read.mpr (eq.mpr h),xm⟩⟩
  · exact iff_of_false (fun h => xm (mem_inter.mp h).2) (fun h => xm (sub h))

theorem complementary_circuits {D : Finset G} (w : SwitchWitness D) :
    ∃ R ∈ shortestFamily D,(w.circuit ∩ R).card + 3 * w.rows.card ≤ w.circuit.card := by
  classical
  obtain ⟨R,fit,act⟩ := w.realizes w.rows Subset.rfl
  let T := w.rows.biUnion w.before
  have sub : T ⊆ w.circuit := biUnion_subset.mpr w.before_sub
  have dis : Disjoint (w.circuit ∩ R) T := by
    apply disjoint_left.mpr
    intro x hit xt
    obtain ⟨i,iy,xl⟩ := mem_biUnion.mp xt
    exact ((act i iy).1 x xl).mp (mem_inter.mp hit).2 iy
  have total := card_le_card (union_subset (show w.circuit ∩ R ⊆ w.circuit from inter_subset_left) sub)
  rw [card_union_of_disjoint dis] at total
  have sz : T.card = 3 * w.rows.card := by
    rw [show T = w.rows.biUnion w.before from rfl,card_biUnion w.before_disjoint,sum_congr rfl w.before_size]
    simp [Nat.mul_comm]
  exact ⟨R,fit,sz ▸ total⟩

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.shatter_markers
#print axioms Green51CircuitSwitches.complementary_circuits
