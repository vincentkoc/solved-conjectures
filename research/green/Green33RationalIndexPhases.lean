import Green33PolynomialDenominatorGrid
import Green33IrrationalPatternDensity
import Green33CompatibleModelAccuracy

/-! A nonrational frequency in a rational polynomial square-root model
makes compatible indices sparse in all translated windows. -/
namespace Green33PolynomialRigidity
open Finset Filter Polynomial Green33CoreSpectrum Green33PolynomialBudgets
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K]

theorem irrational_compatible_sparse (half:∀ z:K,∃ u,u+u=z) (H:ℕ) (S:Finset (Freq K))
    (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (B:ℚ[X]) (degree:0<B.natDegree) (s:ℂ)
    (model:Tendsto (fun n:ℕ=>(Real.sqrt (k n):ℂ)-s*((B.eval (n:ℚ):ℚ):ℂ)) atTop (𝓝 0))
    (a:K) (irr:¬∃ q:ℚ,s*mask (pattern S) a=q) : Sparse (fun n=>compatible K half H (k n) S) := by
  let M:=mask (pattern S) a
  obtain ⟨d,dn,P,pdeg,grid⟩:=denominator_grid B
  have dc:(d:ℂ)≠0:=by exact_mod_cast dn
  let T:=s*M/d
  have rat:¬∃ q:ℚ,T=q:=by
    rintro ⟨q,eq⟩
    apply irr
    exact ⟨q*d,by push_cast;exact (div_eq_iff dc).mp eq⟩
  let f (n:ℕ):ℂ:=((P.eval (n:ℤ):ℤ):ℂ)*T
  have fit:Tendsto (fun n=>(Real.sqrt (k n):ℂ)*M-f n) atTop (𝓝 0):=by
    have lim:=model.mul_const M
    rw [zero_mul] at lim
    convert lim using 1
    funext n
    have eq:((P.eval (n:ℤ):ℤ):ℂ)=(d:ℂ)*((B.eval (n:ℚ):ℚ):ℂ):=by exact_mod_cast grid n
    dsimp [f,T];rw [eq];field_simp
  apply irrational_pattern_sparse P (pdeg ▸ degree) T (mask (offset half S) a) rat
  intro δ dp
  filter_upwards [compatible_model_accuracy half H S k large a f fit δ dp] with n obs hit
  obtain ⟨z,_,_,near⟩:=obs hit
  exact ⟨z,near⟩

#print axioms irrational_compatible_sparse
end Green33PolynomialRigidity
