import Green51FixedReciprocalMomentLimit

/-! # The trace character's cube products over growing binary fields -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs
open scoped BigOperators Topology Classical

namespace Green51ReciprocalCubes

def cubeProduct {K : Type*} [Add K] (f : K → ℤ) : (s : ℕ) → (Fin s → K) → K → ℤ
  | 0,_,x => f x
  | s+1,h,x => cubeProduct f s (Fin.tail h) x*cubeProduct f s (Fin.tail h) (x+h 0)

theorem trace_cube {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]
    (c : K) (s : ℕ) (h : Fin s → K) (x : K) :
    cubeProduct (fun y : K => additive (c*y⁻¹)) s h x =
      additive (c*cubeSum (fun y : K => y⁻¹) s h x) := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih => simp only [cubeProduct,cubeSum,ih,mul_add,additive_sum]

theorem trace_product_limit (s : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)]
    [∀ n, CharP (K n) 2] [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)]
    (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) :
    Tendsto (fun n => ((∑ h : Fin (s+1) → K n,∑ x : K n,
      cubeProduct (fun y : K n => additive (c n*y⁻¹)) (s+1) h x : ℤ):ℝ)/(Fintype.card (K n):ℝ)^(s+1))
      atTop (𝓝 ((2:ℝ)^(s+1)-2)) := by
  simpa only [trace_cube,moment] using fixed_order_limit s K grow c nonzero

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.trace_cube
#print axioms Green51ReciprocalCubes.trace_product_limit
