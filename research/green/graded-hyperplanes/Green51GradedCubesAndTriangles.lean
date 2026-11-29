import Green51GradedMatchingsAndSquares

/-! # Three missing directions at fixed row size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Pointwise Polynomial Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem three_at_size {u v z : G} (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (uv : u≠v) (uz : u≠z) (vz : v≠z) (q k : ℕ) (order : Fintype.card G=8*q) :
    (univ.filter (fun B : Finset G => (u∉B+B ∧ v∉B+B ∧ z∉B+B) ∧ B.card=k)).card =
      (if u+v=z then completeP^(2*q) else cubeP^q).coeff k := by
  split
  · rename_i eq
    subst z
    obtain ⟨t,ht,p⟩ := embedded_polynomial (plane u v) (plane_inj hu hv uv) triangle
    rw [show Fintype.card (F×F)=4 by decide,order] at ht
    have same : t=2*q := by omega
    rw [same,tile_polynomials.2.2.2] at p
    have count := row_frequency (fun i => plane u v (triangle i)) k
    rw [p] at count
    simpa [triangle,plane,Fin.forall_fin_succ] using count
  · rename_i ne
    obtain ⟨t,ht,p⟩ := embedded_polynomial (space u v z) (space_inj hu hv hz uv uz vz ne) three
    rw [show Fintype.card (F×F×F)=8 by decide,order] at ht
    have same : t=q := by omega
    rw [same,tile_polynomials.2.2.1] at p
    have count := row_frequency (fun i => space u v z (three i)) k
    rw [p] at count
    simpa [three,space,Fin.forall_fin_succ] using count

theorem three_at_size_le {u v z : G} (hu : u≠0) (hv : v≠0) (hz : z≠0)
    (uv : u≠v) (uz : u≠z) (vz : v≠z) (q k : ℕ) (order : Fintype.card G=8*q) :
    (univ.filter (fun B : Finset G => (u∉B+B ∧ v∉B+B ∧ z∉B+B) ∧ B.card=k)).card ≤
      (cubeP^q).coeff k := by
  rw [three_at_size hu hv hz uv uz vz q k order]
  split
  · rw [pow_mul,cube_remainder]
    exact add_pow_coeff _ _ _ _
  · rfl

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.three_at_size
#print axioms Green51DirectionProfiles.three_at_size_le
