import Green51PermutationOmissionMinimum

/-! # uniform coefficient sampling of trace matrices -/

open scoped Pointwise

open Green51FibreBalance Green51QuarticGraphs Green51TwistedGraphs
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def matrix (u : I → K) : (I → K) →+ (K →ₗ[F] (I → F)) where
  toFun := reciprocalMap u
  map_zero' := by
    ext s i
    change Algebra.trace F K ((0/u i)*s)=0
    simp
  map_add' x y := by
    ext s i
    change Algebra.trace F K (((x i+y i)/u i)*s)=Algebra.trace F K ((x i/u i)*s)+Algebra.trace F K ((y i/u i)*s)
    rw [add_div,add_mul,map_add]

theorem matrix_value (u b : I → K) (x : K) (i : I) :
    matrix u b x i=Algebra.trace F K ((b i/u i)*x) := rfl

theorem matrix_onto (u : I → K) (nu : ∀ i,u i≠0) : Function.Surjective (matrix u) := by
  intro A
  let c := fun i : I => coefficient A (LinearMap.proj i)
  refine ⟨fun i => c i*u i,?_⟩
  apply LinearMap.ext
  intro x
  funext i
  rw [matrix_value,mul_div_cancel_right₀ _ (nu i)]
  exact (coefficient_eval A (LinearMap.proj i) x).symm

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.matrix_value
#print axioms Green51RandomFrobeniusShears.matrix_onto
