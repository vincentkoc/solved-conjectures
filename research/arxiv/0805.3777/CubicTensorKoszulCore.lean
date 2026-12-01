import FormalConjectures.Arxiv.«0805.3777».TensorRank
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Injectivity of the Koszul flattening after three arbitrary slice substitutions. -/

set_option pp.fullNames true

namespace Arxiv.«0805.3777».ExteriorRank

abbrev Axis := Fin 3
abbrev Positions := Axis × Axis

def flatten (T : Axis → Axis → Axis → ℂ) : Matrix Positions Positions ℂ := fun row col =>
  let b := col.2
  let k := row.2
  (!![0, -T 2 b k, T 1 b k; T 2 b k, 0, -T 0 b k; -T 1 b k, T 0 b k, 0] :
    Matrix Axis Axis ℂ) row.1 col.1

def residual (a b c d e f g : ℂ) (i j k : Axis) : ℂ :=
  (![!![a,1,0; 1,0,0; 0,0,0], !![b,0,1; 0,0,0; 1,0,0],
     !![c,d,e; f,0,1; g,-1,0]] : Axis → Matrix Axis Axis ℂ) k i j

set_option maxRecDepth 4096 in
theorem kernel_zero (a b c d e f g : ℂ) (v : Positions → ℂ)
    (hv : (flatten (residual a b c d e f g)).mulVec v = 0) : v = 0 := by
  have h0 := congrFun hv ((0,0) : Positions)
  have h1 := congrFun hv ((0,1) : Positions)
  have h2 := congrFun hv ((0,2) : Positions)
  have h3 := congrFun hv ((1,0) : Positions)
  have h4 := congrFun hv ((1,1) : Positions)
  have h5 := congrFun hv ((1,2) : Positions)
  have h6 := congrFun hv ((2,0) : Positions)
  have h7 := congrFun hv ((2,1) : Positions)
  have h8 := congrFun hv ((2,2) : Positions)
  simp [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Fin.sum_univ_three,flatten,residual]
    at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have v6 : v (2,0) = 0 := h0
  have v3 : v (1,0) = 0 := h1
  simp [v6,v3] at h2 h3 h4 h5 h6 h7 h8
  have v7 : v (2,1) = 0 := h3
  have v5 : v (1,2) = 0 := h7
  have v0 : v (0,0) = 0 := by linear_combination (h2+h4-h6)/2
  have v4 : v (1,1) = 0 := by linear_combination h6+v0
  have v8 : v (2,2) = 0 := by linear_combination v0-h4
  simp [v0,v4,v5,v7,v8] at h5 h8
  have v1 : v (0,1) = 0 := h5
  have v2 : v (0,2) = 0 := h8
  funext ⟨i,j⟩
  fin_cases i <;> fin_cases j <;> assumption

#print axioms Arxiv.«0805.3777».ExteriorRank.kernel_zero

end Arxiv.«0805.3777».ExteriorRank
