import Green51MixedWeightCharacterBound
import Green51FrobeniusShearExponents
import Green51BooleanCubeDegree

/-! # Boolean degree bounds for projected Frobenius shear terms -/

open scoped Pointwise

open Green51ReciprocalCubes Green51FibreBalance Green53PolynomialColours

namespace Green51ReducedTrace

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem cube_translate_argument (a : K) (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => f (y+a)) s h x = cubeSum f s h (x+a) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeSum,ih,add_right_comm x (h 0) a]

theorem cube_delta (a : K) (f : K → K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeSum (fun y => f (y+a)+f y) s h x = cubeSum f (s+1) (Fin.cons a h) x := by
  rw [cube_add,cube_translate_argument]
  simp only [cubeSum,Fin.tail_cons,Fin.cons_zero,add_comm]

theorem degree_from_cube (d : ℕ) (l : K →+ F) (f : K → K)
    (vanish : ∀ h x,cubeSum f (d+1) h x = 0) : Degree d (fun y => l (f y)) := by
  induction d generalizing f with
  | zero =>
    intro x
    have val := vanish (fun _ => x) 0
    change f 0+f (0+x) = 0 at val
    rw [zero_add] at val
    apply congrArg l
    linear_combination val - CharTwo.add_self_eq_zero (f 0)
  | succ d ih =>
    intro a
    have changeof : fwdDiff a (fun y => l (f y)) = (fun y => l (f (y+a)+f y)) := by
      funext y
      simp [fwdDiff,CharTwo.sub_eq_add]
    rw [changeof]
    exact ih _ (fun h x => (cube_delta a f (d+1) h x).trans (vanish (Fin.cons a h) x))

theorem tower_degree (t : ℕ) (l : K →+ F) (c : ℕ → K) :
    Degree t (fun x => l (tower t c x)) := degree_from_cube t l _ (short_tower t c)

end Green51ReducedTrace

#print axioms Green51ReducedTrace.cube_translate_argument
#print axioms Green51ReducedTrace.cube_delta
#print axioms Green51ReducedTrace.degree_from_cube
#print axioms Green51ReducedTrace.tower_degree
