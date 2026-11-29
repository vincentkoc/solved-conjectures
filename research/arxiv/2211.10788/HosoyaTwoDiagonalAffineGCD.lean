import HosoyaAffineZeroElimination

/-! Any two distinct affine sites on either of the two diagonals have
a fixed positive bound divisible by all their pointwise gcds. -/
namespace Arxiv.«2211.10788».HosoyaAffineAlgebra

private theorem slope_ne (u : AffineSite) (pos : 0<u.step) : u.slope≠0 := by
  rcases u with ⟨s,r,d⟩
  cases s <;> simp_all [AffineSite.slope,signedIndex] <;> omega

private theorem coordinates_injective (u v : AffineSite) (up : 0<u.step) (vp : 0<v.step)
    (slope : u.slope=v.slope) (origin : u.origin=v.origin) : u=v := by
  rcases u with ⟨b,r,d⟩
  rcases v with ⟨c,s,f⟩
  cases b <;> cases c <;> simp_all [AffineSite.slope,AffineSite.origin,signedIndex]

def orderedBound (u v : AffineSite) :=
  (obstructionCoeff (u.slope*v.origin-v.slope*u.origin) (v.slope-u.slope).toNat).im.natAbs

private theorem ordered_pos {u v : AffineSite} (up : 0<u.step) (vp : 0<v.step)
    (ne : u≠v) (ord : u.slope≤v.slope) : 0<orderedBound u v := by
  apply Int.natAbs_pos.mpr
  apply obstruction_nonzero
  rcases lt_or_eq_of_le ord with lt | eq
  · left;omega
  · right
    rw [←eq,←mul_sub]
    exact mul_ne_zero (slope_ne u up) (sub_ne_zero.mpr (fun h => ne (coordinates_injective _ _ up vp eq h.symm)))

def pairBound (u v : AffineSite) := if u.slope≤v.slope then orderedBound u v else orderedBound v u

theorem pair_bound_pos {u v : AffineSite} (up : 0<u.step) (vp : 0<v.step) (ne : u≠v) :
    0<pairBound u v := by
  unfold pairBound
  split
  · exact ordered_pos up vp ne ‹_›
  · exact ordered_pos vp up ne.symm (by omega)

theorem gcd_divides_pair_bound (u v : AffineSite) (t : ℕ) :
    (u.value t).gcd (v.value t)∣pairBound u v := by
  unfold pairBound;split
  · exact common_divides_obstruction u v ‹_› _ t (Nat.gcd_dvd_left ..) (Nat.gcd_dvd_right ..)
  · exact common_divides_obstruction v u (by omega) _ t (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_left ..)

#print axioms pair_bound_pos
#print axioms gcd_divides_pair_bound
end Arxiv.«2211.10788».HosoyaAffineAlgebra
