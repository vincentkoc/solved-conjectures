import Green51FixedSizeExceptionalBounds

/-! # Relative error of the leading count in each slice -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51ProfileLaws Finset Real
open scoped Classical Pointwise
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

noncomputable def fraction (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
    (q k : ℕ) : ℝ := ((selected V {k}).card:ℝ) / incidence q k

theorem fraction_le_one (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) (bound : k≤4*q) :
    fraction V q k ≤ 1 := by
  have qp := Fintype.card_pos (α:=V)
  have ip : 0 < incidence q k := Nat.mul_pos (by omega : 0<8*q-1) (base_pos (2*q) k (by omega))
  rw [fraction, div_le_one (by exact_mod_cast ip)]
  exact_mod_cast (finite_slice q k order pos).1

theorem relative_error (q k : ℕ) (order : Fintype.card V=8*q) (pos : 0<k) (bound : k≤4*q)
    {a : ℝ} (a₀ : 0<a) (a₁ : a<1) :
    (1-a)*(1-fraction V q k) ≤ (8*q)*Real.exp (-(a^2*(k:ℝ)^2/(16*q))) := by
  have qp := Fintype.card_pos (α:=V)
  let d := 8*q-1
  let b := base (2*q) k
  let I := incidence q k
  let E := (selected V {k}).card
  let x := Real.exp (-(a^2*(k:ℝ)^2/(16*q)))
  have den : 0<(I:ℝ) := by
    exact_mod_cast (Nat.mul_pos (show 0<d by dsimp [d]; omega)
      (base_pos (2*q) k (by omega)) : 0<I)
  have cost := deficit_cost q k order pos bound a₀ a₁
  have coeff : d.choose 2≤8*q*d := by
    calc
      _ ≤ d^2 := Nat.choose_le_pow _ _
      _ = d*d := pow_two _
      _ ≤ _ := Nat.mul_le_mul_right d (by dsimp [d]; omega)
  have fac : (d.choose 2:ℝ) ≤ (8*q : ℝ)*(d:ℝ) := by exact_mod_cast coeff
  have denEq : (I:ℝ)=(d:ℝ)*(b:ℝ) := by dsimp [I,incidence,d,b]; norm_cast
  change (1-a)*(1-(E:ℝ)/I) ≤ (8*q)*x
  calc
    _ = ((1-a)*((I:ℝ)-E))/I := by field_simp <;> ring
    _ ≤ ((d.choose 2:ℝ)*b*x)/I := div_le_div_of_nonneg_right cost den.le
    _ ≤ (((8*q:ℝ)*(d:ℝ))*b*x)/I := by gcongr
    _ = _ := by rw [show ((8*q:ℝ)*(d:ℝ))*b*x=(8*q)*x*I by rw [denEq]; ring]; field_simp

end Green51SliceThreshold

#print axioms Green51SliceThreshold.fraction
#print axioms Green51SliceThreshold.fraction_le_one
#print axioms Green51SliceThreshold.relative_error
