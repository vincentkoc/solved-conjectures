import Green41NinePyjamaDirections

/-! # Real parts of the nine stripe normals -/

namespace Green41PyjamaAxisSlopes

open Complex Green41NinePyjamaDirections

theorem slopes (i j : Fin 3) :
    (normal i j).re=1 ∨ (normal i j).re= -1/2 ∨ (normal i j).re=1/3 ∨
    (normal i j).re= -1/6+Real.sqrt 6/3 ∨ (normal i j).re= -1/6-Real.sqrt 6/3 := by
  have h : Real.sqrt 2*Real.sqrt 3=Real.sqrt 6 := by
    rw [←Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    norm_num
  fin_cases i <;> fin_cases j <;> norm_num [normal,layer,root,turn,Complex.mul_re] <;>
    first | left; nlinarith only [h] | right; nlinarith only [h] |
            right; left; nlinarith only [h] | right; right; left; nlinarith only [h] |
            right; right; right; left; nlinarith only [h] | right; right; right; right; nlinarith only [h]

end Green41PyjamaAxisSlopes

#print axioms Green41PyjamaAxisSlopes.slopes
