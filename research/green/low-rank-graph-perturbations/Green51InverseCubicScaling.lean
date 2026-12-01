import Green51GoldCoefficientSums
import Green51MixedWeightCharacterBound

/-! # Dilations of two reciprocal phases on an additive cube -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReciprocalCubes
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

def phase (a b x : K) : K := a*x⁻¹^3+b*x⁻¹

noncomputable def coefficient (j : ℕ) (c : K) (s : ℕ) (h : Fin s → K) (x : K) :=
  c*cubeSum (fun y : K => y⁻¹^j) s h x

theorem cube_phase (a b : K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (phase a b) s h x = coefficient 3 a s h x+coefficient 1 b s h x := by
  unfold phase coefficient
  simp only [pow_one,Green51ReducedTrace.cube_add,Green51ReducedTrace.cube_scaled]

noncomputable def phaseMoment (a b : K) (s : ℕ) : ℤ :=
  mass (fun x : K => additive (phase a b x)) s

theorem moment_formula (a b : K) (s : ℕ) : phaseMoment a b s =
    ∑ h : Fin s → K,∑ x : K,additive (coefficient 3 a s h x+coefficient 1 b s h x) := by
  unfold phaseMoment mass
  simp only [Green51ReducedTrace.trace_product,cube_phase]

theorem rescaled_moment (a b u : K) (nz : u≠0) (s : ℕ) :
    phaseMoment a b s = ∑ h : Fin s → K,∑ x : K,
      additive (coefficient 3 a s h x*u^3+coefficient 1 b s h x*u) := by
  classical
  let e : K ≃ K := Equiv.mulLeft₀ u⁻¹ (inv_ne_zero nz)
  let E : (Fin s → K) ≃ (Fin s → K) := Equiv.arrowCongr (Equiv.refl _) e
  rw [moment_formula,←E.sum_comp (fun h : Fin s → K => ∑ x : K,additive (coefficient 3 a s h x+coefficient 1 b s h x))]
  apply sum_congr rfl
  intro h _
  rw [←e.sum_comp (fun x : K => additive (coefficient 3 a s (E h) x+coefficient 1 b s (E h) x))]
  apply sum_congr rfl
  intro x _
  change additive (coefficient 3 a s (fun i => u⁻¹*h i) (u⁻¹*x)+coefficient 1 b s (fun i => u⁻¹*h i) (u⁻¹*x))=_
  unfold coefficient
  rw [Green51ReciprocalPowers.rescale,Green51ReciprocalPowers.rescale,inv_inv,pow_one u]
  congr 1
  ring

theorem sum_dilations (a b : K) (s : ℕ) :
    ((Fintype.card K:ℤ)-1)*phaseMoment a b s+(Fintype.card K:ℤ)^(s+1) =
    ∑ h : Fin s → K,∑ x : K,∑ u : K,
      additive (coefficient 3 a s h x*u^3+coefficient 1 b s h x*u) := by
  classical
  let z (u : K) := ∑ h : Fin s → K,∑ x : K,
    additive (coefficient 3 a s h x*u^3+coefficient 1 b s h x*u)
  have zero : z 0=(Fintype.card K:ℤ)^(s+1) := by
    simp [z,additive,sign_zero,Fintype.card_fun,pow_succ]
  have ex : (∑ u∈univ.erase (0:K),z u)=((Fintype.card K:ℤ)-1)*phaseMoment a b s := by
    have cs : ∑ u∈univ.erase (0:K),z u = ∑ _u∈univ.erase (0:K),phaseMoment a b s := by
      exact sum_congr rfl (fun u hu => (rescaled_moment a b u (mem_erase.mp hu).1 s).symm)
    have len := card_erase_add_one (mem_univ (0:K))
    have eq : ((univ.erase (0:K)).card:ℤ)+1=(Fintype.card K:ℤ) := by exact_mod_cast len
    rw [cs,sum_const,nsmul_eq_mul,show ((univ.erase (0:K)).card:ℤ)=(Fintype.card K:ℤ)-1 by omega]
  have all := sum_erase_add (s:=univ) z (mem_univ (0:K))
  rw [ex,zero] at all
  rw [all]
  unfold z
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  exact sum_comm

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.cube_phase
#print axioms Green51CompressedCubicRows.moment_formula
#print axioms Green51CompressedCubicRows.rescaled_moment
#print axioms Green51CompressedCubicRows.sum_dilations
