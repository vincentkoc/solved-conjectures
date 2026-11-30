import Green51BooleanEvaluationColumns

/-! # A linear functional recognizing an affine fibre from its evaluation column -/

open scoped Pointwise

open Finset Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51PolynomialWitnesses

def coefficient {n k : ℕ} (f : (𝔽₂ n) →ₗ[F] (Fin k → F)) (y : Fin k → F) (j : Fin k) :
    Option (Fin n) → F
  | none => 1 + y j
  | some i => f (Pi.single i 1) j

theorem coordinate_sum {n k : ℕ} (f : (𝔽₂ n) →ₗ[F] (Fin k → F)) (y : Fin k → F)
    (x : 𝔽₂ n) (j : Fin k) :
    ∑ i : Option (Fin n),coefficient f y j i * bit x i = 1 + y j + f x j := by
  rw [Fintype.sum_option]
  simp only [coefficient,bit,mul_one]
  congr 1
  have expansion : (∑ i : Fin n,x i • (Pi.single i 1 : 𝔽₂ n)) = x := by
    ext p
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  have eq := congrArg (fun v : 𝔽₂ n => f v j) expansion
  simpa [map_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using eq

noncomputable def fibreForm {n k : ℕ} (f : (𝔽₂ n) →ₗ[F] (Fin k → F)) (y : Fin k → F) :
    Columns n k →ₗ[F] F :=
  ∑ a : Fin k → Option (Fin n), (∏ j,coefficient f y j (a j)) • LinearMap.proj (sites a)

theorem fibre_value {n k : ℕ} (f : (𝔽₂ n) →ₗ[F] (Fin k → F)) (y : Fin k → F) (x : 𝔽₂ n) :
    fibreForm f y (column k x) = if f x = y then 1 else 0 := by
  classical
  have formula : fibreForm f y (column k x) = ∏ j, (1 + y j + f x j) := by
    simp only [fibreForm,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,←product_column,
      ←Finset.prod_mul_distrib]
    rw [←Fintype.prod_sum (fun (j : Fin k) (a : Option (Fin n)) => coefficient f y j a * bit x a)]
    exact prod_congr rfl (fun j _ => coordinate_sum f y x j)
  rw [formula]
  by_cases eq : f x = y
  · simp [eq,add_assoc,ZModModule.add_self]
  · obtain ⟨j,bad⟩ : ∃ j,f x j ≠ y j := by simpa [funext_iff] using eq
    have val : ∀ a b : F, a ≠ b → 1 + b + a = 0 := by decide
    rw [Finset.prod_eq_zero (mem_univ j) (val _ _ bad)]
    simp [eq]

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.coordinate_sum
#print axioms Green51PolynomialWitnesses.fibre_value
