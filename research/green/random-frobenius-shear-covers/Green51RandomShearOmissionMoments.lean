import Green51BinaryOrbitIncidenceMoments

/-! # exact first and second moments under uniform random shears -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical BigOperators

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem orbit_moments (u : I → K) (nu : ∀ i,u i≠0) (V : Submodule F (I → F)) (D : Finset K)
    (nz : ∀ x∈D,x≠0) : let a : ℚ := ((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹
    let n : ℚ := D.card
    let Y := survivors D (hit u V)
    (∑ b,(Y b:ℚ))/Fintype.card (I → K)=n*a ∧
      (∑ b,(Y b:ℚ)^2)/Fintype.card (I → K)=n*a+n*(n-1)*a^2 := by
  classical
  let a : ℚ := ((2:ℚ)^Module.finrank F ((I → F) ⧸ V))⁻¹
  let C := hit u V
  let T : ℚ := Fintype.card (I → K)
  have first := congrArg (Nat.cast : ℕ → ℚ) (first_sum D C)
  have second := congrArg (Nat.cast : ℕ → ℚ) (square_sum D C)
  push_cast at first second
  have one (x : K) (hx : x∈D) : ((C x).card:ℚ)/T=a := single_rate u nu V (nz x hx)
  have two (x : K) (hx : x∈D) (y : K) (hy : y∈D) :
      ((C x∩C y).card:ℚ)/T=if x=y then a else a^2 := by
    by_cases h : x=y
    · subst y; simp [one x hx]
    · rw [if_neg h];exact double_rate u nu V (nz x hx) (nz y hy) h
  change (∑ b,(survivors D C b:ℚ))/T=D.card*a ∧ (∑ b,(survivors D C b:ℚ)^2)/T=
    D.card*a+D.card*(D.card-1)*a^2
  constructor
  · rw [first,Finset.sum_div]
    calc _=∑ _∈D,a := sum_congr rfl one
         _=_ := by simp
  · rw [second,Finset.sum_div]
    calc _=∑ x∈D,∑ y∈D, (if x=y then a else a^2) := by
           apply sum_congr rfl
           intro x hx
           rw [Finset.sum_div]
           apply sum_congr rfl
           intro y hy
           calc _ = ((C x∩C y).card:ℚ)/T := by
                    apply congrArg (fun S : Finset (I → K) => (S.card:ℚ)/T)
                    ext b
                    simp only [mem_inter]
                _ = _ := two x hx y hy
         _=_ := diagonal_terms D a (a^2)

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.orbit_moments
