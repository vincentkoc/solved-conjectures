import Green51PlaneRepresentatives

/-! # Affine relabelings preserve the minimum-row constraints -/

namespace Green51AffineRows
open Finset
abbrev Move := Fin 11

def rowOp : Move → Row → Row := ![
  ![4, 5, 6, 7, 1, 0, 3, 2],
  ![6, 4, 7, 5, 2, 0, 3, 1],
  ![0, 7, 2, 5, 4, 3, 6, 1],
  ![0, 3, 4, 7, 2, 1, 6, 5],
  ![0, 2, 1, 3, 4, 6, 5, 7],
  ![7, 6, 5, 4, 3, 2, 1, 0],
  ![2, 3, 0, 1, 6, 7, 4, 5],
  ![7, 6, 3, 2, 5, 4, 1, 0],
  ![1, 0, 3, 2, 5, 4, 7, 6],
  ![7, 6, 3, 2, 4, 5, 0, 1],
  ![3, 2, 1, 0, 7, 6, 5, 4]]
def axisOp : Move → Axis → Axis := ![
  ![4, 1, 6, 3, 0, 5, 2],
  ![1, 0, 2, 3, 5, 4, 6],
  ![0, 2, 1, 4, 3, 5, 6],
  ![0, 3, 4, 2, 1, 6, 5],
  ![1, 0, 2, 3, 5, 4, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![0, 3, 4, 1, 2, 5, 6],
  ![0, 1, 2, 3, 4, 5, 6],
  ![2, 3, 6, 1, 0, 5, 4],
  ![0, 1, 2, 3, 4, 5, 6]]
def swaps : Move → ℕ := ![45, 45, 0, 0, 0, 75, 102, 75, 85, 30, 51]
def digitOp (u:Move) (a:Axis) (d:Fin 3) : Fin 3 :=
  if (swaps u).testBit a.val then -d else d
def rename (u:Move) (o:Profile) (a:Axis) := digitOp u a (o (axisOp u a))

theorem row_bij (u:Move) : Function.Bijective (rowOp u) := by revert u;decide +kernel
theorem axis_bij (u:Move) : Function.Bijective (axisOp u) := by revert u;decide +kernel

theorem live_rename (u:Move) (o:Profile) (a:Axis) : live (rename u o) a ↔ live o (axisOp u a) := by
  have h : ∀ (u:Move) (a:Axis) (d:Fin 3), digitOp u a d≠0 ↔ d≠0 := by decide +kernel
  exact h u a _

theorem sees_rename (u:Move) (o:Profile) (r:Row) (a:Axis) :
    sees (rename u o) r a ↔ sees o (rowOp u r) (axisOp u a) := by
  have h : ∀ (u:Move) (a:Axis) (r:Row) (d:Fin 3),
    hit (axisCol a (decide (digitOp u a d=2))) r =
      hit (axisCol (axisOp u a) (decide (d=2))) (rowOp u r) ∨ d=0 := by decide +kernel
  rcases h u a r (o (axisOp u a)) with eq|z
  · exact and_congr (live_rename u o a) (congrArg (·=true) eq).to_iff
  · have no : ¬live o (axisOp u a) := fun n => n z
    exact ⟨fun h => (no ((live_rename u o a).1 h.1)).elim,fun h => (no h.1).elim⟩

theorem rigid_rename (u:Move) (o:Profile) (h:Rigid (rename u o)) : Rigid o := by
  intro w pos stable
  let w' (a:Axis) := w (axisOp u a)
  have loadEq (r:Row) : rowMass (rename u o) w' r=rowMass o w (rowOp u r) := by
    unfold rowMass
    simp_rw [sees_rename]
    exact (Equiv.ofBijective _ (axis_bij u)).sum_comp (fun a => if sees o (rowOp u r) a then w a else 0)
  have tightEq (r:Row) : Tight (rename u o) w' r ↔ Tight o w (rowOp u r) := by
    constructor
    · intro low s
      obtain ⟨t,rfl⟩ := (row_bij u).2 s
      simpa [←loadEq] using low t
    · intro low s
      rw [loadEq,loadEq]
      exact low _
  have pos' : ∀ a,live (rename u o) a → 0<w' a := fun a ha => pos _ ((live_rename u o a).1 ha)
  have stable' : Stable (rename u o) w' := by
    intro a b ne ha hb
    obtain ⟨r,low,pair⟩ := stable (axisOp u a) (axisOp u b)
      (fun eq => ne ((axis_bij u).1 eq)) ((live_rename u o a).1 ha) ((live_rename u o b).1 hb)
    obtain ⟨z,rfl⟩ := (row_bij u).2 r
    exact ⟨z,(tightEq z).2 low,(sees_rename u o z a).2 pair.1,(sees_rename u o z b).2 pair.2⟩
  rcases h w' pos' stable' with small|⟨r,allRows,low⟩
  · left
    intro a b ha hb
    obtain ⟨a,rfl⟩ := (axis_bij u).2 a
    obtain ⟨b,rfl⟩ := (axis_bij u).2 b
    exact congrArg _ (small a b ((live_rename u o a).2 ha) ((live_rename u o b).2 hb))
  · right
    refine ⟨rowOp u r,?_,?_⟩
    · intro a
      obtain ⟨b,rfl⟩ := (axis_bij u).2 a
      exact (sees_rename u o r b).1 (allRows b)
    · intro s ne
      obtain ⟨t,rfl⟩ := (row_bij u).2 s
      exact (tightEq t).1 (low t (fun eq => ne (congrArg _ eq)))
end Green51AffineRows

#print axioms Green51AffineRows.Move
#print axioms Green51AffineRows.rowOp
#print axioms Green51AffineRows.axisOp
#print axioms Green51AffineRows.swaps
#print axioms Green51AffineRows.digitOp
#print axioms Green51AffineRows.rename
#print axioms Green51AffineRows.row_bij
#print axioms Green51AffineRows.axis_bij
#print axioms Green51AffineRows.live_rename
#print axioms Green51AffineRows.sees_rename
#print axioms Green51AffineRows.rigid_rename
