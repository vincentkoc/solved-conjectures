import Green33SquarefreeMaskDivisibility
import Green33RationalIndexPhases
import Green33IntegralFourierOffsets

/-! A quotient whose order misses the squarefree part of the model
forces an irrational coefficient and hence sparse compatible indices. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum Green33SquareRootSieve
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

theorem pattern_integral (half:∀ z:K,∃ u,u+u=z) (S:Finset (Freq K)) (a:K) :
    IsIntegral ℤ (mask (pattern S) a) := by
  by_cases zero:a=0
  · subst a
    let R:=integralClosure ℤ ℂ
    change (∑ j:Freq K,j.val (-0)*(pattern S j:ℂ))∈R
    apply R.sum_mem;intro j _
    simp only [neg_zero,AddChar.map_zero_eq_one,one_mul,pattern]
    split_ifs <;> simp
  exact (mask_integrals S half a zero).1

theorem squarefree_incompatible (half:∀ z:K,∃ u,u+u=z) (largeK:1<Fintype.card K)
    (H:ℕ) (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (B:ℚ[X]) (deg:0<B.natDegree)
    (d:ℕ) (dp:0<d) (sf:Squarefree d) (missing:¬d∣Fintype.card K)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-(Real.sqrt (d:ℝ):ℂ)*((B.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0)) :
    Sparse (fun n=>∃ S,compatible K half H (k n) S) := by
  apply (sparse_union univ (fun S n=>compatible K half H (k n) S) _).eventually_mono
  · exact .of_forall (fun _ ⟨S,hit⟩=>⟨S,mem_univ _,hit⟩)
  intro S _
  obtain ⟨a,irr⟩:∃ a:K,¬∃ q:ℚ,(Real.sqrt (d:ℝ):ℂ)*mask (pattern S) a=q:=by
    by_contra! rat
    let :Nontrivial K:=Fintype.one_lt_card_iff_nontrivial.mp largeK
    obtain ⟨c,cn⟩:=exists_ne (0:K)
    exact missing (squarefree_dvd_card c cn _ (fun j=>by simp only [pattern];split_ifs <;> simp)
      d dp sf (pattern_integral half S) rat)
  exact irrational_compatible_sparse half H S k large B deg _ model a irr

#print axioms pattern_integral
#print axioms squarefree_incompatible
end Green33PolynomialRigidity
