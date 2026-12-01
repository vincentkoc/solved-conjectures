import PoissonPlaneLinearRemainder

/-! The two-variable normal form in the original rank-one Poisson algebra. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K]

noncomputable abbrev px : Plane K := MvPolynomial.X (.inl 0)
noncomputable abbrev py : Plane K := MvPolynomial.X (.inr 0)

noncomputable def uncoords : K[X][X] →ₐ[K] Plane K := aevalTower (aeval px) py

theorem uncoords_coords (p : Plane K) : uncoords (coords p) = p := by
  have eq : uncoords.comp coords = AlgHom.id K (Plane K) := by
    apply MvPolynomial.algHom_ext
    rintro (i | i) <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      simp [uncoords,coords,px,py]
  exact DFunLike.congr_fun eq p

theorem original_normal_form [CharZero K] (φ : Plane K →ₐ[K] Plane K)
    (hφ : IsPoissonEndomorphism φ) (hd : (coords (φ px)).natDegree = 1) :
    ∃ (a u v : K) (b H : K[X]), a*u = -1 ∧
      φ py = aeval (φ px) H + (MvPolynomial.C u * px + MvPolynomial.C v) ∧
      φ px = MvPolynomial.C a * py + aeval px b := by
  have jac : jacobian (coords (φ px)) (coords (φ py)) = 1 := by
    rw [←coords_bracket,(isPoissonEndomorphism_one_iff φ).mp hφ,map_one]
  obtain ⟨a,u,v,b,H,au,hf,hg⟩ := linear_normal_form jac hd
  refine ⟨a,u,v,b,H,au,?_,?_⟩
  · have eq := congrArg (uncoords (K:=K)) hg
    simp only [uncoords_coords,map_add,←aeval_algHom_apply] at eq
    simpa [uncoords,uncoords_coords] using eq
  · have eq := congrArg (uncoords (K:=K)) hf
    rw [uncoords_coords] at eq
    simpa [uncoords] using eq

#print axioms Arxiv.«math.0608009».LeadingCoordinates.uncoords_coords
#print axioms Arxiv.«math.0608009».LeadingCoordinates.original_normal_form

end Arxiv.«math.0608009».LeadingCoordinates
