import Green51LowRankTraceObservations
import Green51FrobeniusMissedVectors

/-! # Cubic graph rows with arbitrary additive perturbations of controlled rank -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51CubicOmissions Green51TwistedGraphs Green51ReducedTrace
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def forms (u : I → K) : (I → K) →ₗ[F] (K →ₗ[F] (I → F)) :=
  LinearMap.mk₂ F (fun (v : I → K) (x : K) (i : I) => Algebra.trace F K ((v i/u i)*x))
    (fun v w x => by ext i; simp only [Pi.add_apply,add_div,add_mul,map_add])
    (fun s v x => by rcases (show ∀ z:F,z=0 ∨ z=1 from by decide) s with rfl|rfl <;> ext i <;> simp)
    (fun v x y => by ext i; simp only [Pi.add_apply,mul_add,map_add])
    (fun s v x => by rcases (show ∀ z:F,z=0 ∨ z=1 from by decide) s with rfl|rfl <;> ext i <;> simp)

noncomputable def perturbed (r : ℕ) (a b : K) (c : ℕ → K) (L : K →ₗ[F] (I → K)) (i : I) : K →+ K :=
  part (r+1) a b c + ((LinearMap.proj i).comp L).toAddMonoidHom

noncomputable def family (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (L : K →ₗ[F] (I → K)) (z : I → K) (i : I) :=
  shear (u i) (perturbed r (a i) (b i) (fun j => c j i) L i) (z i)

noncomputable def observed (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (L : K →ₗ[F] (I → K)) (p : K×K) : I → F :=
  view r (fun j => reciprocalMap u (c j)) ((forms u).comp L) (leftMap u b a) (rightMap u b a) p

theorem perturbed_trace (r : ℕ) (u a b : I → K) (c : ℕ → I → K) (L : K →ₗ[F] (I → K))
    {h : K} (t : K) (i : I) (nu : u i≠0) (nh : h≠0) :
    observed r u a b c L (h,t) i =
      Algebra.trace F K ((t*h^3+perturbed r (a i) (b i) (fun j => c j i) L i h)/(u i*h^3)) := by
  change (series (r+1) (fun j => reciprocalMap u (c j)) h+forms u (L h) (h⁻¹^3)+leftMap u b a h⁻¹+rightMap u b a t) i=_
  have eq := row_trace (r+1) u a b c t i nu nh
  simp only [Pi.add_apply] at eq ⊢
  change _+Algebra.trace F K (((L h) i/u i)*(h⁻¹)^3)+_+_=_
  rw [show ∀ x y v w : F,x+y+v+w=x+v+w+y by intros; abel,eq,←map_add]
  apply congrArg
  change _ = (t*h^3+(part (r+1) (a i) (b i) (fun j => c j i) h+(L h) i))/(u i*h^3)
  field_simp [nu,nh]
  ring

theorem missed_row [Fintype I] (r : ℕ) (u a b : I → K) (c : ℕ → I → K)
    (L : K →ₗ[F] (I → K)) (z : I → K) {h t : K} (nh : h≠0) (odd : Algebra.trace F K 1=1)
    (zero : observed r u a b c L (h,t)=0)
    (avoid : ∀ i,u i=0 → t*h^3≠perturbed r (a i) (b i) (fun j => c j i) L i h) :
    (h,t*h^3)∈missed (family r u a b c L z) := by
  apply (mem_missed _ _ _).mpr
  refine ⟨nh,fun i => ?_⟩
  by_cases nu : u i=0
  · rintro ⟨x,hx⟩
    unfold family at hx
    rw [nu,degenerate_row] at hx
    exact avoid i nu hx.symm
  · intro hx
    have hit := (shear_hit (u i) (perturbed r (a i) (b i) (fun j => c j i) L i) (z i) h (t*h^3) nu nh odd).mp hx
    have no := congrFun zero i
    change observed r u a b c L (h,t) i=0 at no
    rw [perturbed_trace r u a b c L t i nu nh] at no
    exact zero_ne_one (no.symm.trans hit)

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.perturbed_trace
#print axioms Green51CompressedCubicRows.missed_row
