import Green55TwistedSquareBound

/-! # The ordinary correlation form on two copies of the split space -/

open Finset Green55SplitPhaseCharacters Green55TriangleHilbertSchmidt
  Green55TwistedConvolutionFormula Green55TwistedSquareBound

namespace Green55SplitPhaseCorrelation

abbrev Space (p m : ℕ) := V p m × V p m

variable {p m : ℕ} [NeZero p]

noncomputable def phase (x y : Space p m) : ℂ := character x.1 y.2

noncomputable def raw (A B C : Space p m → ℂ) : ℂ :=
  ∑ x, ∑ y, A x * B y * C (x-y) * phase x y

noncomputable def mass (a : Space p m → ℂ) : ℝ := ∑ x, ‖a x‖^2

theorem physical (A B C : Space p m → ℂ) :
    raw A B C = twisted (fun u s => A (u,s)) (fun v t => B (v,t)*character t v)
      (fun w h => C (w,h)) := by
  classical
  let F (z y : Space p m) := A (y+z) * B y * C z * phase (y+z) y
  have hs (y : Space p m) : (∑ x, A x * B y * C (x-y) * phase x y) = ∑ z, F z y := by
    rw [← Equiv.sum_comp (Equiv.addLeft y) (fun x => A x * B y * C (x-y) * phase x y)]
    simp [F,add_comm]
  unfold raw
  rw [sum_comm]
  simp_rw [hs]
  rw [sum_comm,Fintype.sum_prod_type,twisted]
  apply sum_congr rfl
  intro w _
  simp_rw [Fintype.sum_prod_type (f := fun y : Space p m => F (w,_) y)]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  apply sum_congr rfl
  intro h _
  change A (v+w,t+h) * B (v,t) * C (w,h) * character (v+w) t = _
  rw [add_left,symmetric v t,symmetric w t]
  ring

theorem raw_bound (A B C : Space p m → ℂ) :
    ‖raw A B C‖^2 ≤ (Fintype.card (V p m) : ℝ) * mass A * mass B * mass C := by
  rw [physical]
  have hb : squareMass (fun v t => B (v,t) * character t v) = mass B := by
    simp [squareMass,mass,Fintype.sum_prod_type,AddChar.norm_apply]
  have h := square_bound (fun u s => A (u,s)) (fun v t => B (v,t)*character t v)
    (fun w h => C (w,h))
  rw [hb] at h
  simpa only [squareMass,mass,Fintype.sum_prod_type] using h

end Green55SplitPhaseCorrelation

#print axioms Green55SplitPhaseCorrelation.physical
#print axioms Green55SplitPhaseCorrelation.raw_bound
