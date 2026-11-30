import Green51SystematicCircuitSwitches
import Green51ShortestCircuitCount

/-! # Independent six-point traces of shortest odd circuits -/

open scoped Pointwise

open Finset Green51CircuitTrades Green53ParityThreshold Green51RowPacking Green51GirthFrame
open scoped BigOperators Classical
namespace Green51CircuitSwitches

variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem from_presentation (D : Finset G) (g loss : ℕ) (pres : Presented D g loss) :
    ∃ w : SwitchWitness D, g ≤ w.circuit.card ∧ w.circuit.card ≤ 3 * w.rows.card + 1105 * loss + 7656 := by
  classical
  obtain ⟨C,Z,short,gl,zd,dim,⟨p,hp,H,bh,hd,ind,zeq⟩,S,A,sc,az,rep,⟨q⟩⟩ := pres
  obtain ⟨Y,yx,ybound,L,ls,pdis,coord,lc⟩ :=
    private_pairs A q.rows Z (fun i _ => az i) q.gain
  have cz : Disjoint C Z := by rw [zeq]; exact external_disjoint short hp bh ind
  let v : (↑D : Type _) ↪ G := Function.Embedding.subtype _
  have mark (i : D) (hi : i ∈ Y) : v i ∉ C ∪ Z := by
    obtain ⟨sub,sz⟩ := ls i hi
    have htwo := card_le_card sub
    rw [sz] at htwo
    have outside := row_marker short hp bh ind (S i) (A i) (sc i) (zeq ▸ az i) htwo
    rw [(rep i).2,←zeq] at outside
    exact outside
  obtain ⟨w,wc,count⟩ := build_switches D C Z q.removed S A L Y short zd cz (fun i _ => sc i)
    (fun i _ => az i) mark (fun i _ => (rep i).2)
    (fun _ hu _ hv ne => q.disjoint_rows (yx hu) (yx hv) ne)
    (fun i hi => q.triple_size i (yx hi)) pdis (fun i hi => (ls i hi).2) coord
  have labels : Y.biUnion L ⊆ Z := biUnion_subset.mpr (fun i hi => (ls i hi).1.trans (az i))
  have ent := card_sdiff_add_card_eq_card labels
  rw [lc] at ent
  have rem := q.removed_bound
  have cover := q.missing_positions
  have budget := q.label_budget
  refine ⟨w,wc ▸ gl,?_⟩
  rw [wc]
  omega

end Green51CircuitSwitches

#print axioms Green51CircuitSwitches.from_presentation
