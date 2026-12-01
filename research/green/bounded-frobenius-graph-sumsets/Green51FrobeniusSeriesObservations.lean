import Green51FrobeniusTowerCancellation
import Green51PolarBooleanDegrees
import Green51OcticModelSpectrum

/-! # Linear observations of finite Frobenius shears -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs Green53PolynomialColours
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K V : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [AddCommGroup V] [Module F V]

noncomputable def series (r : ℕ) (D : ℕ → K →ₗ[F] V) (x : K) : V :=
  ∑ j∈range r,D j (x^(4*2^j-3))

theorem series_projection (r : ℕ) (D : ℕ → K →ₗ[F] V) (l : Module.Dual F V) (x : K) :
    l (series r D x) = Algebra.trace F K (tower r (fun j => coefficient (D j) l) x) := by
  classical
  simp only [series,tower,map_sum,coefficient_eval]

theorem series_degree (r : ℕ) (D : ℕ → K →ₗ[F] V) (l : Module.Dual F V) :
    Degree r (fun x => l (series r D x)) := by
  simp only [series_projection]
  exact tower_degree r (Algebra.trace F K).toAddMonoidHom _

theorem series_character (r : ℕ) (D : ℕ → K →ₗ[F] V) (A B : K →ₗ[F] V) (l : Module.Dual F V) :
    (∑ p : (K×K)×K,sign (l (series r D p.1.1+A p.1.2+B p.2))) =
      (∑ x : K,additive (tower r (fun j => coefficient (D j) l) x))*
        (if coefficient A l=0 then (Fintype.card K:ℤ) else 0)*
        (if coefficient B l=0 then (Fintype.card K:ℤ) else 0) := by
  classical
  have one (x y z : K) : sign (l (series r D x+A y+B z)) =
      additive (tower r (fun j => coefficient (D j) l) x)*additive (coefficient A l*y)*additive (coefficient B l*z) := by
    simp only [map_add,series_projection,coefficient_eval A,coefficient_eval B,additive,sign_sum]
  simp only [Fintype.sum_prod_type,one,←mul_sum,orthogonal,←sum_mul]

end Green51ReducedTrace

#print axioms Green51ReducedTrace.series_projection
#print axioms Green51ReducedTrace.series_degree
#print axioms Green51ReducedTrace.series_character
