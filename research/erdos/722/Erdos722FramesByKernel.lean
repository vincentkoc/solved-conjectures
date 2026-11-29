import Erdos722FramesByRange
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Counting linear maps with an exact relation space -/
namespace Erdos722.SlopeCensus
open Module
noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def mapsWithKernel (W : Submodule F U) : {f : U →ₗ[F] V // LinearMap.ker f=W} ≃ Frame (U ⧸ W) V where
  toFun f := ⟨W.liftQ f.1 f.2.ge,LinearMap.ker_eq_bot.mp (W.ker_liftQ_eq_bot f.1 f.2.ge f.2.le)⟩
  invFun g := ⟨g.1.comp W.mkQ,by rw [LinearMap.ker_comp,LinearMap.ker_eq_bot.mpr g.2,Submodule.comap_bot,Submodule.ker_mkQ]⟩
  left_inv f := by apply Subtype.ext;ext;rfl
  right_inv g := by
    apply Subtype.ext
    ext x
    rfl

theorem kernel_fibre_card [Finite U] [Finite V] (W : Submodule F U) :
    Nat.card {f : U →ₗ[F] V // LinearMap.ker f=W} = frameCount (finrank F V) (finrank F U-finrank F W) := by
  let : Finite (U ⧸ W) := Finite.of_surjective _ W.mkQ_surjective
  rw [Nat.card_congr (mapsWithKernel W),frame_card_all]
  have dim := Submodule.finrank_quotient_add_finrank W
  congr 1
  omega

#print axioms mapsWithKernel
#print axioms kernel_fibre_card
end
end Erdos722.SlopeCensus
