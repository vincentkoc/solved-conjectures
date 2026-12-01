import FormalConjectures.Arxiv.«math.0608009».PoissonConjecture
import PoissonPlanePowerShears

/-! A direct comparison with the catalog's canonical pair of Poisson variables. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K]

abbrev Plane (K : Type*) [Field K] := MvPolynomial (Fin 1 ⊕ Fin 1) K

noncomputable def coords : Plane K →ₐ[K] K[X][X] :=
  MvPolynomial.aeval (Sum.elim (fun _ => C X) (fun _ => X))

@[simp] theorem coords_x : coords (MvPolynomial.X (.inl (0 : Fin 1)) : Plane K) = C X := by
  simp [coords]
@[simp] theorem coords_y : coords (MvPolynomial.X (.inr (0 : Fin 1)) : Plane K) = X := by
  simp [coords]

theorem dx_C (a : K[X]) : dx (C a) = C a.derivative := by
  ext i
  by_cases hi : i = 0 <;> simp [coeff_C,hi]

theorem dx_X : dx (X : K[X][X]) = 0 := by
  ext i
  by_cases hi : i = 1 <;> simp [coeff_X,hi,eq_comm (a := 1)]

theorem coords_pderiv (p : Plane K) :
    coords (MvPolynomial.pderiv (.inl 0) p) = dx (coords p) ∧
    coords (MvPolynomial.pderiv (.inr 0) p) = (coords p).derivative := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have eq : coords (MvPolynomial.C a) = C (C a) := by simp [coords]
    simp [eq,dx_C]
  | add p q hp hq => simp [hp.1,hp.2,hq.1,hq.2]
  | mul_X p i hp =>
    rcases i with i | i <;> obtain rfl : i = 0 := Subsingleton.elim _ _ <;>
      simp [Derivation.leibniz, derivative_mul, smul_eq_mul, MvPolynomial.pderiv_X,
        hp.1,hp.2,dx_C,dx_X,add_comm,mul_comm]

theorem coords_bracket (p q : Plane K) :
    coords (MvPolynomial.poissonBracket p q) = jacobian (coords p) (coords q) := by
  simp [MvPolynomial.poissonBracket,jacobian,(coords_pderiv p).1,
    (coords_pderiv p).2,(coords_pderiv q).1,(coords_pderiv q).2]

theorem original_leading_degrees [CharZero K] (φ : Plane K →ₐ[K] Plane K)
    (hφ : IsPoissonEndomorphism φ) :
    let F := coords (φ (MvPolynomial.X (.inl 0)))
    let G := coords (φ (MvPolynomial.X (.inr 0)))
    0 < F.natDegree → 0 < G.natDegree →
      F.natDegree * G.leadingCoeff.natDegree = G.natDegree * F.leadingCoeff.natDegree := by
  dsimp only
  apply degree_relation
  rw [←coords_bracket, (isPoissonEndomorphism_one_iff φ).mp hφ,map_one]

#print axioms Arxiv.«math.0608009».LeadingCoordinates.coords_x
#print axioms Arxiv.«math.0608009».LeadingCoordinates.coords_y
#print axioms Arxiv.«math.0608009».LeadingCoordinates.dx_C
#print axioms Arxiv.«math.0608009».LeadingCoordinates.dx_X
#print axioms Arxiv.«math.0608009».LeadingCoordinates.coords_pderiv
#print axioms Arxiv.«math.0608009».LeadingCoordinates.coords_bracket
#print axioms Arxiv.«math.0608009».LeadingCoordinates.original_leading_degrees

end Arxiv.«math.0608009».LeadingCoordinates
