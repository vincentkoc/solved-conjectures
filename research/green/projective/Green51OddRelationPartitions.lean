import Green51OddRelationCharts
import Green51PackedRowPartitions
import Green51FourDimensionalPacking

/-! # A single partition compatible with every binary relation -/

namespace Green51AffineRows
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι]

/-- The minimum is attained at u. The bins have odd overlap with every odd relation and even overlap with every even relation. -/
theorem partition_kernel (K:Submodule Bit (ι → Bit)) (dim:Module.finrank Bit K≤4)
    (u:K) (odd:readOn K univ u=1)
    (small:∀ x:K,readOn K univ x=1 → (supportOn univ u.val).card≤(supportOn univ x.val).card) :
    ∃ k:ℕ, k%2=1 ∧ (supportOn univ u.val).card≤k+2*(((supportOn univ u.val).card/3+2)/3) ∧
      ∃ P:Fin k → Finset ι,(∀ j x,readOn K (P j) x=readOn K univ x) ∧ ∀ i,∃! j,i∈P j := by
  classical
  obtain ⟨v,valid,onto⟩ := row_chart K dim u odd
  let w := weights univ v
  have matchSet (r:Row) (x:K) (eq:∀ i,hit (v i) r=decide (x.val i=1)) (S:Finset ι) :
      S.filter (fun i => hit (v i) r)=supportOn S x.val := by
    ext i
    simp [supportOn,eq]
  have fit (r:Row) (x:K) (eq:∀ i,hit (v i) r=decide (x.val i=1)) :
      mass w r=(supportOn univ x.val).card := by
    rw [show w=weights univ v from rfl,mass_weights,matchSet r x eq]
  have rowOdd (r:Row) : mass w r%2=1 := by
    obtain ⟨x,po,eq⟩ := valid r
    rw [fit r x eq]
    rw [eval_card] at po
    exact Nat.odd_iff.mp (ZMod.natCast_eq_one_iff_odd.mp po)
  have floor : floorMass w=(supportOn univ u.val).card := by
    obtain ⟨r,e⟩ := onto u odd
    refine le_antisymm ((inf'_le (mass w) (mem_univ r)).trans_eq (fit r u e)) (le_inf' _ _ ?_)
    intro s _
    obtain ⟨x,po,eq⟩ := valid s
    rw [fit s x eq];exact small x po
  obtain ⟨k,pack,ko,lower⟩ := folded_width w rowOdd
  obtain ⟨P,_,rows,unique⟩ := realize pack
  refine ⟨k,ko,floor ▸ lower,P,fun j => from_odd_fibre (readOn K univ) (readOn K (P j)) u odd ?_,
    fun i => unique i (mem_univ i)⟩
  intro x h
  obtain ⟨r,eq⟩ := onto x h
  have p := rows j r
  rw [matchSet r x eq] at p
  exact (eval_card K _ x).trans (ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_iff.mpr p))
end Green51AffineRows

#print axioms Green51AffineRows.partition_kernel
