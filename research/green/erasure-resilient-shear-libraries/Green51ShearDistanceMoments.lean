import Green51LowWeightTraceWords

/-! # Exact first and second moments of the number of low-weight shear words -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions Green51LabelledCoverPaths
open scoped Classical BigOperators

namespace Green51ShearErasureCodes

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V]

noncomputable def low {t : ℕ} (d : ℕ) (φ : Module.Dual F V) (B : Fin t → V) : ℝ :=
  @ite ℝ ((support B φ).card≤d) (Classical.propDecidable _) 1 0

noncomputable def countLow {t : ℕ} (U : Finset (Module.Dual F V)) (d : ℕ) (B : Fin t → V) : ℝ :=
  ∑ φ∈U,low d φ B

noncomputable def pairMass {I : Type*} (i j : I) (h : ℝ) : ℝ :=
  @ite ℝ (i=j) (Classical.propDecidable _) h (h^2)

theorem mean_low_pair {t : ℕ} {φ ψ : Module.Dual F V} (hp : φ≠0) (hq : ψ≠0) (d : ℕ) :
    finite_mean (fun B : Fin t → V => low d φ B*low d ψ B) =
      pairMass φ ψ (mass t d) := by
  classical
  unfold pairMass
  split_ifs with eq
  · subst ψ
    convert word_mass hp t d using 1
    apply congrArg finite_mean
    funext B
    by_cases h : (support B φ).card≤d <;> simp [low,h]
  · convert pair_word_mass hp hq eq t d using 1
    apply congrArg finite_mean
    funext B
    by_cases h : (support B φ).card≤d <;> by_cases j : (support B ψ).card≤d <;> simp [low,h,j]

theorem diagonal_sum {I : Type*} (U : Finset I) (h : ℝ) :
    (∑ i∈U,∑ j∈U,pairMass i j h) = (U.card:ℝ)*h+(U.card:ℝ)*((U.card:ℝ)-1)*h^2 := by
  classical
  have inner (i : I) (hi : i∈U) : (∑ j∈U,pairMass i j h) = (U.card:ℝ)*h^2+(h-h^2) := by
    calc
      _ = ∑ j∈U,(h^2+if j=i then h-h^2 else 0) := by
        apply sum_congr rfl
        intro j _
        by_cases same : i=j
        · subst j
          simp [pairMass]
        · simp [pairMass,same,Ne.symm same]
      _ = _ := by simp [sum_add_distrib,hi]
  calc
    _ = ∑ _i∈U,((U.card:ℝ)*h^2+(h-h^2)) := sum_congr rfl inner
    _ = _ := by simp;ring

theorem moments {t : ℕ} (d : ℕ) (U : Finset (Module.Dual F V)) (nz : ∀ φ∈U,φ≠0) :
    let h := mass t d
    finite_mean (countLow (t:=t) U d)=(U.card:ℝ)*h ∧
    finite_mean (fun B : Fin t → V => (countLow U d B)^2) =
      (U.card:ℝ)*h+(U.card:ℝ)*((U.card:ℝ)-1)*h^2 := by
  classical
  constructor
  · unfold countLow
    rw [finite_mean_sum]
    calc
      _ = ∑ _i∈U,mass t d := by
        apply sum_congr rfl
        intro i hi
        exact word_mass (nz i hi) t d
      _ = _ := by simp
  · have exp (B : Fin t → V) : (countLow U d B)^2=∑ φ∈U,∑ ψ∈U,low d φ B*low d ψ B := by
      simp only [countLow,pow_two,sum_mul,mul_sum]
      exact sum_comm
    simp_rw [exp]
    rw [finite_mean_sum]
    calc
      _ = ∑ φ∈U,∑ ψ∈U,pairMass φ ψ (mass t d) := by
        apply sum_congr rfl
        intro φ hp
        rw [finite_mean_sum]
        apply sum_congr rfl
        intro ψ hq
        exact mean_low_pair (t:=t) (nz φ hp) (nz ψ hq) d
      _ = _ := diagonal_sum U (mass t d)

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.low
#print axioms Green51ShearErasureCodes.countLow
#print axioms Green51ShearErasureCodes.pairMass
#print axioms Green51ShearErasureCodes.mean_low_pair
#print axioms Green51ShearErasureCodes.diagonal_sum
#print axioms Green51ShearErasureCodes.moments
