import Green51TightPlaneProfiles
import Green51ParityBinPacking

/-! # Plane orientations at a terminal column system -/

namespace Green51AffineRows
open Finset
def floorMass (w:Cell) := univ.inf' univ_nonempty (mass w)
def stuck (w:Cell) := ∀ c d:Col,2≤c.val → 2≤d.val → c≠d → 0<w c → 0<w d →
  ∃ r, mass w r=floorMass w ∧ hit c r=true ∧ hit d r=true

def orientation (w:Cell) (a:Axis) : Fin 3 :=
  if 0<w (axisCol a false) then 1 else if 0<w (axisCol a true) then 2 else 0
def weight (w:Cell) (a:Axis) := w (axisCol a false)+w (axisCol a true)
def activeCol (w:Cell) (a:Axis) := axisCol a (decide (orientation w a=2))

theorem pair_exclusive {w:Cell} (stop:stuck w) (a:Axis) :
    w (axisCol a false)=0 ∨ w (axisCol a true)=0 := by
  by_contra! both
  have props : ∀ a, 2≤(axisCol a false).val ∧ 2≤(axisCol a true).val ∧ axisCol a false≠axisCol a true :=
    by decide +kernel
  obtain ⟨r,_,first,second⟩ := stop _ _ (props a).1 (props a).2.1 (props a).2.2
    (Nat.pos_of_ne_zero both.1) (Nat.pos_of_ne_zero both.2)
  simp [alternate,first] at second

theorem column_sum (f:Col → ℕ) :
    (∑ c,f c) = f 0+f 1+∑ a:Axis,(f (axisCol a false)+f (axisCol a true)) := by
  simp [Fin.sum_univ_succ,axisCol]
  omega

theorem row_decompose {w:Cell} (stop:stuck w) (r:Row) :
    mass w r=w 1+rowMass (orientation w) (weight w) r := by
  rw [mass,column_sum,hit_zero,hit_one]
  simp only [Bool.false_eq_true,if_false,if_true,zero_add]
  apply congrArg (w 1+·)
  unfold rowMass
  apply sum_congr rfl
  intro a _
  rcases pair_exclusive stop a with z|z <;>
    by_cases h:0<w (axisCol a true) <;> by_cases t:0<w (axisCol a false) <;>
    simp_all [orientation,weight,live,sees,Nat.not_lt]

theorem live_weight (w:Cell) {a:Axis} (h:live (orientation w) a) :
    0 < weight w a ∧ 0<w (activeCol w a) := by
  by_cases e:0<w (axisCol a false) <;> by_cases f:0<w (axisCol a true) <;>
    simp_all [live,orientation,activeCol,weight]

set_option maxHeartbeats 900000 in
theorem stable_profile {w:Cell} (stop:stuck w) : Stable (orientation w) (weight w) := by
  intro a b ne ha hb
  have props : ∀ (a b:Axis) (u v:Bool),2≤(axisCol a u).val ∧ (a≠b → axisCol a u≠axisCol b v) :=
    by decide +kernel
  let u := decide (orientation w a=2)
  let v := decide (orientation w b=2)
  have pa := props a b u v
  have pb := props b a v u
  obtain ⟨r,low,yes,no⟩ := stop (activeCol w a) (activeCol w b) pa.1 pb.1 (pa.2 ne)
    (live_weight w ha).2 (live_weight w hb).2
  refine ⟨r,?_,⟨ha,yes⟩,hb,no⟩
  intro s
  have le : floorMass w ≤ mass w s := inf'_le (mass w) (mem_univ s)
  rw [←low,row_decompose stop r,row_decompose stop s] at le
  exact Nat.le_of_add_le_add_left le

end Green51AffineRows

#print axioms Green51AffineRows.floorMass
#print axioms Green51AffineRows.stuck
#print axioms Green51AffineRows.orientation
#print axioms Green51AffineRows.weight
#print axioms Green51AffineRows.activeCol
#print axioms Green51AffineRows.pair_exclusive
#print axioms Green51AffineRows.column_sum
#print axioms Green51AffineRows.row_decompose
#print axioms Green51AffineRows.live_weight
#print axioms Green51AffineRows.stable_profile
