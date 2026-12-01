import Green51ReciprocalObservationLimit

/-! # Linear observations of an inverse element beside bounded-degree polynomial data -/

open scoped Pointwise

open Algebra Filter Green51FibreBalance Green53PolynomialColours
open scoped Classical Topology

namespace Green51TwistedGraphs

variable {K V : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
variable [AddCommGroup V] [Module F V]

noncomputable def coefficient (A : K →ₗ[F] V) (l : Module.Dual F V) : K :=
  ((traceForm F K).toDual (traceForm_nondegenerate F K)).symm (l.comp A)

theorem coefficient_eval (A : K →ₗ[F] V) (l : Module.Dual F V) (x : K) :
    l (A x)=Algebra.trace F K (coefficient A l*x) := by
  change (l.comp A) x=(traceForm F K) (coefficient A l) x
  simp [coefficient]

theorem linear_joint [Fintype V] [Fintype (Module.Dual F V)]
    (d : ℕ) (K : ℕ → Type*) [∀ n,Field (K n)] [∀ n,CharP (K n) 2]
    [∀ n,Algebra F (K n)] [∀ n,Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (P : ∀ n,K n → V) (A : ∀ n,K n →ₗ[F] V)
    (degrees : ∀ n (l : Module.Dual F V),Degree d (fun x => l (P n x))) (v : V) :
    Tendsto (fun n => mass (fun x => P n x+A n x⁻¹) v-
      mass (fun xy : K n×K n => P n xy.1+A n xy.2) v) atTop (𝓝 0) :=
  joint_comparison d K grow P (fun n => A n) (fun n => coefficient (A n))
    (fun n => coefficient_eval (A n)) degrees v

end Green51TwistedGraphs

#print axioms Green51TwistedGraphs.coefficient_eval
#print axioms Green51TwistedGraphs.linear_joint
