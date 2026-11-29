import Green51ScaledPlanePacking
import Green51RepeatedCutSlots
import Green51OddRelationCharts

/-! # Partitions with bounded multiplicity in every direction -/

namespace Green51AffineRows
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem repeat_weights (b:ℕ) (v:ι → Col) :
    weights (univ:Finset (ι×Fin b)) (fun p => v p.1)=b • weights univ v := by
  classical
  funext c
  have eq : (univ:Finset (ι×Fin b)).filter (fun p => v p.1=c) =
      (univ.filter (fun i => v i=c)) ×ˢ (univ:Finset (Fin b)) := by
    ext ⟨i,s⟩;simp only [mem_filter,mem_univ,true_and,mem_product,and_true]
  change _=b*(weights univ v c)
  unfold weights;rw [eq,card_product,card_univ,Fintype.card_fin,Nat.mul_comm]

theorem scaled_partitions (K:Submodule Bit (ι → Bit)) (dim:Module.finrank Bit K≤4)
    (u:K) (po:readOn K univ u=1)
    (small:∀ x:K,readOn K univ x=1 → (supportOn univ u.val).card≤(supportOn univ x.val).card)
    (b:ℕ) :
    ∃ k:ℕ,b*(supportOn univ u.val).card≤k+2*((b*((supportOn univ u.val).card/3)+2)/3) ∧
      ∃ P:Fin k → Finset ι,(∀ j x,readOn K (P j) x=readOn K univ x) ∧
        ∀ i,(univ.filter (fun j => i∈P j)).card≤b := by
  classical
  obtain ⟨v,valid,onto⟩ := row_chart K dim u po
  let w := weights univ v
  have fit (r:Row) (x:K) (eq:∀ i,hit (v i) r=decide (x.val i=1)) :
      mass w r=(supportOn univ x.val).card := by
    rw [show w=weights univ v from rfl,mass_weights]
    congr 1
    ext i;simp [supportOn,eq]
  have rowOdd (r:Row) : mass w r%2=1 := by
    obtain ⟨x,h,e⟩ := valid r
    rw [fit r x e]
    rw [eval_card] at h
    exact Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp h)
  have floor : floorMass w=(supportOn univ u.val).card := by
    obtain ⟨r,eq⟩ := onto u po
    refine le_antisymm ((inf'_le _ (mem_univ r)).trans_eq (fit r u eq)) (le_inf' _ _ ?_)
    intro s _
    obtain ⟨x,h,e⟩ := valid s
    rw [fit s x e];exact small x h
  obtain ⟨k,pack,lower⟩ := multiple_width w rowOdd b
  rw [floor] at lower
  change Packed (b • weights univ v) k at pack
  rw [←repeat_weights] at pack
  obtain ⟨P,_,rows,partition⟩ := realize pack
  have each (p) := partition p (mem_univ p)
  refine ⟨k,lower,fun j => collapse (P j),fun j => from_odd_fibre _ _ u po ?_,missed_slots P each⟩
  intro x h
  obtain ⟨r,eq⟩ := onto x h
  have hits : (P j).filter (fun p => hit (v p.1) r)=
      supportOn (P j) (fun p => x.val p.1) := by
    ext p;simp [supportOn,eq]
  have parity := rows j r
  rw [hits] at parity
  let rep := fun p:ι×Fin b => x.val p.1
  have repSum : (∑ p∈P j,rep p) = ((supportOn (P j) rep).card:Bit) := by
    let z : (⊤:Submodule Bit (ι×Fin b → Bit)) := ⟨rep,Submodule.mem_top⟩
    exact (eval_sum _ (P j) z).symm.trans (eval_card _ (P j) z)
  rw [eval_sum,slot_sum]
  exact repSum.trans (ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr parity))
end Green51AffineRows

#print axioms Green51AffineRows.repeat_weights
#print axioms Green51AffineRows.scaled_partitions
