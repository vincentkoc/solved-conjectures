import Green33SquarefreePatternSieve

/-! At a rational polynomial model, each individual sign pattern is
sparse in all windows or has integer mask amplitudes on every fiber. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem integral_or_sparse (half:∀ z:K,∃ u,u+u=z) (H:ℕ) (S:Finset (Freq K))
    (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (F:ℚ[X]) (fd:0<F.natDegree)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-((F.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0)) :
    (∃ y:K→ℤ,∀ x,mask (pattern S) x=(y x:ℂ)) ∨ Sparse (fun n=>compatible K half H (k n) S) := by
  by_cases rat:∀ a:K,∃ q:ℚ,mask (pattern S) a=q
  · choose y eq using fun a=>(pattern_integral half S a).exists_int_iff_exists_rat.mp (rat a)
    exact Or.inl ⟨y,eq⟩
  push Not at rat
  obtain ⟨a,irr⟩:=rat
  right
  apply irrational_compatible_sparse half H S k large F fd 1 (by simpa only [one_mul] using model) a
  simpa only [one_mul,not_exists] using irr

#print axioms integral_or_sparse
end Green33PolynomialRigidity
