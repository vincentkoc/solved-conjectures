import Green33CompatibleQuotientMask
import Mathlib.Analysis.Real.Sqrt

/-! At a compatible index, each fiber population lies on a specified integer
lattice. A model for the square root preserves that lattice observation
with a vanishing error. -/
namespace Green33PolynomialRigidity
open Finset Filter Green33CoreSpectrum
open scoped Classical Topology
variable {K:Type*} [AddCommGroup K] [Fintype K]

theorem compatible_model_accuracy (half:∀ z:K,∃ u,u+u=z) (H:ℕ) (S:Finset (Freq K))
    (k:ℕ→ℕ) (large:Tendsto k atTop atTop) (a:K) (f:ℕ→ℂ)
    (model:Tendsto (fun n=>(Real.sqrt (k n):ℂ)*mask (pattern S) a-f n) atTop (𝓝 0)) :
    ∀ δ:ℝ,0<δ → ∀ᶠ n:ℕ in atTop,compatible K half H (k n) S →
      ∃ z:ℤ,(Fintype.card K:ℤ)∣z+k n ∧
        ‖(z:ℂ)-(Real.sqrt (k n):ℂ)*mask (pattern S) a-mask (offset half S) a‖≤
          (Fintype.card (Freq K):ℝ)*(((H:ℝ)+6)/2)/Real.sqrt (k n) ∧
        ‖(z:ℂ)-f n-mask (offset half S) a‖<δ := by
  let c:ℝ:=Fintype.card (Freq K)*(((H:ℝ)+6)/2)
  have root:Tendsto (fun n=>Real.sqrt (k n)) atTop atTop:=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp large)
  have shrink:Tendsto (fun n=>c/Real.sqrt (k n)) atTop (𝓝 0):=root.const_div_atTop _
  have total:=shrink.add (tendsto_zero_iff_norm_tendsto_zero.mp model)
  rw [zero_add] at total
  intro δ dp
  filter_upwards [total.eventually_lt_const dp] with n small hit
  obtain ⟨z,dv,close⟩:=hit a
  refine ⟨z,dv,close,?_⟩
  calc
    _ = ‖((z:ℂ)-(Real.sqrt (k n):ℂ)*mask (pattern S) a-mask (offset half S) a)+
        ((Real.sqrt (k n):ℂ)*mask (pattern S) a-f n)‖ := by congr 1;ring
    _ ≤ _ := norm_add_le ..
    _ < δ := (add_le_add_left close _).trans_lt small

#print axioms compatible_model_accuracy
end Green33PolynomialRigidity
