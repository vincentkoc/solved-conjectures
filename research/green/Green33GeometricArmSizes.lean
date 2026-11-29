import Mathlib

/-! Narrow geometric size classes for arbitrary families of interval rectangles. -/
namespace Green33GeometricCells

def logarithmicSize (n:ℕ) := n.log2
def sizeBand (n:ℕ) := 1000*n/2^n.log2-1000

private theorem scaled_floor (n:ℕ) : 1000*n/2^n.log2<2000 := by
  apply (Nat.div_lt_iff_lt_mul (by positivity)).2
  have h:=Nat.lt_log2_self (n:=n)
  rw [pow_succ] at h
  omega

theorem sizeBand_lt (n:ℕ) : sizeBand n<1000 := by
  have h:=scaled_floor n
  unfold sizeBand
  omega

private theorem scaled_lower {n:ℕ} (pos:0<n) : 1000≤1000*n/2^n.log2 := by
  apply (Nat.le_div_iff_mul_le (by positivity)).2
  exact Nat.mul_le_mul_left 1000 (Nat.log2_self_le pos.ne')

theorem same_band_ratio {u v:ℕ} (up:0<u) (vp:0<v)
    (octave:logarithmicSize u=logarithmicSize v) (band:sizeBand u=sizeBand v) :
    1000*u≤1001*v := by
  change u.log2=v.log2 at octave
  unfold sizeBand at band
  have hu:=scaled_lower up
  have hv:=scaled_lower vp
  rw [octave] at band hu
  have div : 1000*u/2^v.log2=1000*v/2^v.log2 := by omega
  have lo:=Nat.lt_mul_div_succ (1000*u) (b:=2^v.log2) (by positivity)
  rw [div,Nat.mul_add,Nat.mul_one,Nat.mul_comm (2^v.log2) _] at lo
  have hi:=Nat.div_mul_le_self (1000*v) (2^v.log2)
  have step:=Nat.log2_self_le vp.ne'
  omega

/-- A longer target certified by a pair from the same two size classes
preserves the coarser interval efficiency inequalities. -/
theorem coarser_cell_counts {u v x y L J h:ℕ}
    (first:1000*u≤1001*x) (second:1000*v≤1001*y)
    (load:3000*(x*y)≤3001*L) (hits:2999*L≤3000*h)
    (ref:2999*J≤3000*(u*v)) (inc:L≤J) :
    300*(x*y)≤301*J ∧ 299*J≤300*h := by
  constructor
  · omega
  · nlinarith only [Nat.mul_le_mul first second,load,hits,ref]

#print axioms sizeBand_lt
#print axioms same_band_ratio
#print axioms coarser_cell_counts
end Green33GeometricCells
