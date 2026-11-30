import Green41NinePyjamaDirections

/-! # Equilateral and reflection symmetries of the nine directions -/

namespace Green41NineStripeSymmetries

open Complex Green41NinePyjamaDirections Green41RotatedStripeProjection
open scoped ComplexConjugate

theorem root_mul (a b : Fin 3) : root (a+b) = root a*root b := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  fin_cases a <;> fin_cases b <;>
    first | change root 0 = _ | change root 1 = _ | change root ⟨2,by decide⟩ = _
  all_goals apply Complex.ext <;>
    norm_num [root,Complex.mul_re,Complex.mul_im,Fin.reduceFinMk] <;> nlinarith

theorem shift (i j k : Fin 3) : normal i (j+k) = root k*normal i j := by
  rw [normal,root_mul,normal]
  ring

theorem reflect (i j : Fin 3) : normal (-i) (-j)=conj (normal i j) := by
  have u : ∀ a : Fin 3, layer (-a)=conj (layer a) := by
    intro a
    fin_cases a <;> first | change layer 0 = _ | change layer 1 = _ | change layer ⟨2,by decide⟩ = _
    all_goals simp [layer]
  have v : ∀ a : Fin 3, root (-a)=conj (root a) := by
    intro a
    fin_cases a <;> first | change root 0 = _ | change root 1 = _ | change root ⟨2,by decide⟩ = _
    all_goals apply Complex.ext <;> norm_num [root,Fin.reduceFinMk] <;> ring
  simp [normal,u,v]

theorem rotated_proj (u v x : ℂ) (h : normSq u=1) : proj (u*v) (u*x)=proj v x := by
  have a : conj u*u=1 := by rw [mul_comm,mul_conj,h,ofReal_one]
  unfold proj
  rw [map_mul,show conj u*conj v*(u*x) = (conj u*u)*(conj v*x) by ring,a,one_mul]

theorem reflected_proj (v x : ℂ) : proj (conj v) (conj x)=proj v x := by
  simp [proj,Complex.mul_re]

end Green41NineStripeSymmetries

#print axioms Green41NineStripeSymmetries.shift
#print axioms Green41NineStripeSymmetries.reflect
