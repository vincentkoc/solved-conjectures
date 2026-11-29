import Mathlib

/-! # Affine plane incidence on the eight odd rows -/

namespace Green51AffineRows
open Finset
abbrev Col := Fin 16
abbrev Row := Fin 8
abbrev Axis := Fin 7

def mask : Col → ℕ := ![0,255,170,85,204,51,102,153,240,15,90,165,60,195,150,105]
def hit (c:Col) (r:Row) : Bool := (mask c).testBit r.val
def join (c d:Col) : Col := ⟨(c.val ^^^ d.val)%16,by omega⟩
def axisCol (a:Axis) (b:Bool) : Col := ⟨2*(a.val+1)+(if b then 1 else 0),by split <;> omega⟩

theorem hit_zero : ∀ r,hit 0 r=false := by decide +kernel
theorem hit_one : ∀ r,hit 1 r=true := by decide +kernel
theorem hit_join : ∀ c d r, hit (join c d) r = xor (hit c r) (hit d r) := by decide +kernel
theorem alternate : ∀ a r, hit (axisCol a true) r = !(hit (axisCol a false) r) := by decide +kernel
theorem unique_axis : ∀ c:Col,c=0 ∨ c=1 ∨ ∃ a b,axisCol a b=c := by decide +kernel

def mass (w:Col → ℕ) (r:Row) : ℕ := ∑ c, if hit c r then w c else 0
def weights {α:Type*} (A:Finset α) (v:α → Col) (c:Col) : ℕ := (A.filter (fun a => v a=c)).card

theorem mass_weights {α:Type*} (A:Finset α) (v:α → Col) (r:Row) :
    mass (weights A v) r = (A.filter (fun a => hit (v a) r)).card := by
  classical
  let f (a:α) := if hit (v a) r then (1:ℕ) else 0
  have row (c:Col) : (if hit c r then weights A v c else 0)=
      ∑ a∈A.filter (fun a => v a=c),f a := by
    have same (a:α) (h:a∈A.filter (fun a => v a=c)) : f a=(if hit c r then 1 else 0) := by
      simp [f,(mem_filter.mp h).2]
    rw [sum_congr rfl same]
    by_cases e : hit c r <;> simp [weights,e]
  unfold mass
  simp_rw [row]
  rw [sum_fiberwise_of_maps_to (fun a (_:a∈A) => mem_univ (v a))]
  simp [f]
end Green51AffineRows

#print axioms Green51AffineRows.Col
#print axioms Green51AffineRows.Row
#print axioms Green51AffineRows.Axis
#print axioms Green51AffineRows.mask
#print axioms Green51AffineRows.hit
#print axioms Green51AffineRows.join
#print axioms Green51AffineRows.axisCol
#print axioms Green51AffineRows.hit_zero
#print axioms Green51AffineRows.hit_one
#print axioms Green51AffineRows.hit_join
#print axioms Green51AffineRows.alternate
#print axioms Green51AffineRows.unique_axis
#print axioms Green51AffineRows.mass
#print axioms Green51AffineRows.weights
#print axioms Green51AffineRows.mass_weights
