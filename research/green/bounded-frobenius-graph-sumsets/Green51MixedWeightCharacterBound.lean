import Green51PolarTraceCharacterBound

/-! # An elementary uniform character bound with a smaller-weight remainder -/

open scoped Pointwise

open Finset Green51ReciprocalCubes Green51FibreBalance Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] {s : ℕ}

theorem cube_add (f g : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => f y+g y) s h x = cubeSum f s h x+cubeSum g s h x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeSum,ih]; abel

theorem mixed_character_bound {A : Type*} [Fintype A] (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ)
    (bounded : ∀ a j,b a j ≤ L) (t : A) (g : Equiv.Perm (Fin (s+1))) (largest : ∀ a,weight (b a) ≤ weight (b t))
    (unique : ∀ a,weight (b a) = weight (b t) → a = t) (large : 1 < weight (b t))
    (zero : b t (g 0) = 0) (injective : Function.Injective (b t)) (nonzero : c t ≠ 0)
    (f : K → K) (flat : ∀ h x,cubeSum f (s+1) h x = 0) :
    |((∑ y : K,additive ((∑ a,c a*y^(weight (b a)))+f y) : ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1))
      ≤ (((weight (b t)-1)*2^L:ℕ):ℝ)/(Fintype.card K:ℝ) := by
  classical
  have ne := coefficient_nonzero b c L t g largest unique large zero injective nonzero
  have deg := coefficient_degree b c L (weight (b t)) largest
  apply le_trans _ (div_le_div_of_nonneg_right (Nat.cast_le.mpr deg) (by positivity))
  apply rotated_bound _ (polarCoefficient b c L) ne L
  intro h z x
  rw [trace_product,cube_add,flat,add_zero,←trace_product]
  exact character_difference b c L bounded h z x

theorem single_character_bound (b : Fin (s+1) → ℕ) (c : K) (L : ℕ)
    (bounded : ∀ j,b j ≤ L) (large : 1 < weight b) (zero : b 0 = 0)
    (injective : Function.Injective b) (nonzero : c ≠ 0) (f : K → K) (flat : ∀ h x,cubeSum f (s+1) h x = 0) :
    |((∑ y : K,additive (c*y^(weight b)+f y) : ℤ):ℝ)/(Fintype.card K:ℝ)|^(2^(s+1))
      ≤ (((weight b-1)*2^L:ℕ):ℝ)/(Fintype.card K:ℝ) := by
  simpa using mixed_character_bound (fun _ : Unit => b) (fun _ => c) L (fun _ => bounded) ()
    (Equiv.refl _) (fun _ => le_rfl) (fun _ _ => Subsingleton.elim ..) large zero injective nonzero f flat

end Green51ReducedTrace

#print axioms Green51ReducedTrace.cube_add
#print axioms Green51ReducedTrace.mixed_character_bound
#print axioms Green51ReducedTrace.single_character_bound
