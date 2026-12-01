import Green51BinaryCubeMeanSquares

/-! # Uniform correlation bounds from additive cube products -/

open scoped Pointwise

open Finset
open scoped BigOperators Classical

namespace Green51ReciprocalCubes

variable {K : Type*} [AddCommGroup K] [Fintype K]

noncomputable def meanMass (f : K → ℤ) (s : ℕ) : ℝ :=
  (mass f s:ℝ)/(Fintype.card K:ℝ)^(s+1)

private theorem scaled_square {a b q t : ℝ} (hq : 0 < q) (ht : 0 < t) (h : a^2 ≤ t*b) :
    (a/(t*q))^2 ≤ b/(t*q*q) := by
  calc _ = a^2/(t^2*q^2) := by rw [div_pow,mul_pow]
       _ ≤ (t*b)/(t^2*q^2) := div_le_div_of_nonneg_right h (by positivity)
       _ = _ := by field_simp [ht.ne',hq.ne'] <;> ring

theorem mean_step (f : K → ℤ) (s : ℕ) : (meanMass f s)^2 ≤ meanMass f (s+1) := by
  have pos : (0:ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have raw : (mass f s:ℝ)^2 ≤ (Fintype.card K:ℝ)^s*(mass f (s+1):ℝ) := by
    exact_mod_cast cube_cauchy f s
  simpa only [meanMass,pow_succ (Fintype.card K:ℝ) (s+1),pow_succ (Fintype.card K:ℝ) s] using
    scaled_square pos (pow_pos pos s) raw

theorem iterated_cauchy (f : K → ℤ) (s : ℕ) :
    |meanMass f 0|^(2^(s+1)) ≤ meanMass f (s+1) := by
  induction s with
  | zero => simpa using mean_step f 0
  | succ s ih =>
    have h := (pow_le_pow_left₀ (by positivity : 0 ≤ |meanMass f 0|^(2^(s+1))) ih 2).trans (mean_step f (s+1))
    rwa [←pow_mul,←pow_succ] at h

theorem product_twist (f g : K → ℤ) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeProduct (fun y => f y*g y) s h x=cubeProduct f s h x*cubeProduct g s h x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    simp only [cubeProduct,ih]
    ring

theorem phase_bound (f g : K → ℤ) (s : ℕ)
    (flat : ∀ h x,cubeProduct g (s+1) h x=1) :
    |((∑ x : K, f x*g x:ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1)) ≤ meanMass f (s+1) := by
  have h := iterated_cauchy (fun x => f x*g x) s
  simp only [meanMass,mass_zero,zero_add,pow_one] at h ⊢
  simpa only [mass,product_twist,flat,mul_one] using h

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.mean_step
#print axioms Green51ReciprocalCubes.iterated_cauchy
#print axioms Green51ReciprocalCubes.product_twist
#print axioms Green51ReciprocalCubes.phase_bound
