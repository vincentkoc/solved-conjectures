import Green51KleitmanSpectrum
import Green53FoldedCube

/-! # A polynomial in cube adjacency with antipodal support -/

open Finset Green53Threshold Green53FoldedCube
open scoped Classical
namespace Green51DiametricSpectrum

abbrev BinaryCube (n : ℕ) := Fin n → ZMod 2

/-- A step across the coordinate axes, shifted by a scalar multiple of the identity. -/
noncomputable def step (n r j : ℕ) :
    (BinaryCube n → ℝ) →ₗ[ℝ] (BinaryCube n → ℝ) where
  toFun f x := (∑ i : Fin n, f (x + Pi.single i 1)) - ((n:ℝ) - 2 * r - 2 * j - 1) * f x
  map_add' f g := by ext x; simp only [Pi.add_apply, sum_add_distrib]; ring
  map_smul' a f := by ext x; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ←mul_sum]; ring

noncomputable def antipode (n r : ℕ) :
    (BinaryCube n → ℝ) →ₗ[ℝ] (BinaryCube n → ℝ) where
  toFun f x := (-1:ℝ)^r * f (x + fun _ => 1)
  map_add' f g := by ext x; simp [mul_add]
  map_smul' a f := by ext x; simp; ring

/-- A degree-`d` polynomial in cube adjacency composed with antipodal translation. -/
noncomputable def operator (n r : ℕ) : ℕ → (BinaryCube n → ℝ) →ₗ[ℝ] (BinaryCube n → ℝ)
  | 0 => antipode n r
  | d + 1 => (step n r d).comp (operator n r d)

private theorem antipodal_character {n : ℕ} (S : Finset (Fin n)) (x : BinaryCube n) :
    character S (x + fun _ => 1) = (-1:ℝ)^S.card * character S x := by
  rw [char_add]
  have ones : character S (fun _ => 1) = (-1:ℝ)^S.card := by norm_num [character, spin]
  rw [ones, mul_comm]

theorem operator_character (n r d : ℕ) (S : Finset (Fin n)) :
    operator n r d (character S) = weight r d S.card • character S := by
  induction d with
  | zero =>
    ext x
    change (-1:ℝ)^r * character S (x + fun _ => 1) = weight r 0 S.card * character S x
    rw [antipodal_character]
    simp [weight, pow_add, mul_assoc]
  | succ d ih =>
    rw [operator, LinearMap.comp_apply, ih, map_smul, weight_succ]
    funext x
    change weight r d S.card * ((∑ i : Fin n, character S (x + Pi.single i 1)) -
      ((n:ℝ) - 2 * r - 2 * d - 1) * character S x) = _ * character S x
    have fc := folded_character S x
    rw [antipodal_character, Fintype.card_fin] at fc
    have eq : (∑ i : Fin n, character S (x + Pi.single i 1)) =
        ((n:ℝ) - 2 * S.card) * character S x := by linarith only [fc]
    rw [eq]
    ring

private theorem adjacent {n : ℕ} (x : BinaryCube n) (i : Fin n) :
    hammingDist (x + fun _ => 1) (x + Pi.single i 1 + fun _ => 1) ≤ 1 := by
  let S := univ.filter (fun j : Fin n => (x j + 1) ≠ (x j + (Pi.single i 1 : BinaryCube n) j + 1))
  have sub : S ⊆ {i} := by
    intro j hj
    by_contra h
    have ji : j ≠ i := by simpa using h
    exact (mem_filter.mp hj).2 (by simp [Pi.single_eq_of_ne ji])
  simpa [S, hammingDist] using (card_le_card sub)

theorem antipodal_dist {n : ℕ} (x y : BinaryCube n) :
    hammingDist (x + fun _ => 1) y + hammingDist x y = n := by
  have bit : ∀ a b : ZMod 2, (a + 1 ≠ b) ↔ a = b := by decide
  have h := card_filter_add_card_filter_not (s:=(univ : Finset (Fin n))) (fun i => x i = y i)
  simpa [hammingDist, bit] using h

theorem operator_local (n r d : ℕ) (f : BinaryCube n → ℝ) (x : BinaryCube n)
    (hz : ∀ y, hammingDist (x + fun _ => 1) y ≤ d → f y = 0) :
    operator n r d f x = 0 := by
  induction d generalizing x with
  | zero =>
    change (-1:ℝ)^r * f (x + fun _ => 1) = 0
    rw [hz _ (by simp), mul_zero]
  | succ d ih =>
    have here := ih x (fun y hy => hz y (by omega))
    have near (i : Fin n) : operator n r d f (x + Pi.single i 1) = 0 := by
      apply ih
      intro y hy
      apply hz
      have ht := hammingDist_triangle (x + fun _ => 1) (x + Pi.single i 1 + fun _ => 1) y
      have ha := adjacent x i
      omega
    change (∑ i, operator n r d f (x + Pi.single i 1)) - _ * operator n r d f x = 0
    simp [here, near]

end Green51DiametricSpectrum

#print axioms Green51DiametricSpectrum.BinaryCube
#print axioms Green51DiametricSpectrum.step
#print axioms Green51DiametricSpectrum.antipode
#print axioms Green51DiametricSpectrum.operator
#print axioms Green51DiametricSpectrum.operator_character
#print axioms Green51DiametricSpectrum.antipodal_dist
#print axioms Green51DiametricSpectrum.operator_local
