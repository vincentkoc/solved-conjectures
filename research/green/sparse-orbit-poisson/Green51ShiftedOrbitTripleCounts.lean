import Green51SparsePowerOrbitSpectrum

/-! # Shifted triple counts in a binary power image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51FrobeniusCubicOrbit
open scoped Classical

namespace Green51SparseOrbitCounts

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def tripleCount (D : Finset K) (a : K) : ℤ :=
  ∑ x∈D,∑ y∈D,∑ z∈D,if x+y+z+a=0 then 1 else 0

theorem triple_identity (D : Finset K) (a : K) :
    (Fintype.card K : ℤ)*tripleCount D a =
      ∑ c : K,spectrum D c^3*additive (a*c) := by
  classical
  calc
    _ = ∑ x∈D,∑ y∈D,∑ z∈D,∑ c : K,additive ((x+y+z+a)*c) := by
      simp only [tripleCount,mul_sum,orthogonal]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      split <;> simp
    _ = ∑ c : K,∑ x∈D,∑ y∈D,∑ z∈D,additive ((x+y+z+a)*c) := by
      simp_rw [sum_comm (s:=D) (t:=univ)]
    _ = _ := by
      simp only [spectrum,pow_succ,pow_zero,one_mul,sum_mul,mul_sum,add_mul,additive_sum]
      apply sum_congr rfl
      intro c _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro z _
      ring

end Green51SparseOrbitCounts

#print axioms Green51SparseOrbitCounts.tripleCount
#print axioms Green51SparseOrbitCounts.triple_identity
