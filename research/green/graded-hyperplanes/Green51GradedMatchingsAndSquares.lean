import Green51FourIndependencePolynomials
import Green51GradedMissingDirections

/-! # One or two missing directions at fixed row size -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Pointwise Polynomial Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

theorem one_at_size {u : G} (hu : u≠0) (q k : ℕ) (order : Fintype.card G=2*q) :
    (univ.filter (fun B : Finset G => u∉B+B ∧ B.card=k)).card = (edgeP^q).coeff k := by
  obtain ⟨t,ht,p⟩ := embedded_polynomial (line u) (line_inj hu) one
  rw [show Fintype.card F=2 by decide,order] at ht
  have same : t=q := by omega
  rw [same,tile_polynomials.1] at p
  have eq := row_frequency (fun i => line u (one i)) k
  rw [p] at eq
  simpa [one,line] using eq

theorem two_at_size {u v : G} (hu : u≠0) (hv : v≠0) (uv : u≠v)
    (q k : ℕ) (order : Fintype.card G=4*q) :
    (univ.filter (fun B : Finset G => (u∉B+B ∧ v∉B+B) ∧ B.card=k)).card =
      (squareP^q).coeff k := by
  obtain ⟨t,ht,p⟩ := embedded_polynomial (plane u v) (plane_inj hu hv uv) two
  rw [show Fintype.card (F×F)=4 by decide,order] at ht
  have same : t=q := by omega
  rw [same,tile_polynomials.2.1] at p
  have eq := row_frequency (fun i => plane u v (two i)) k
  rw [p] at eq
  simpa [two,plane,Fin.forall_fin_succ] using eq

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.one_at_size
#print axioms Green51DirectionProfiles.two_at_size
