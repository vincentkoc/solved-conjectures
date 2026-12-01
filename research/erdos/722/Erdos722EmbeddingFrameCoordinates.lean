import Erdos722TwoPencilEmbeddings
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Tactic.FinCases

/-! The ordered images of infinity, zero and one give the target frame
coordinates of any injection. Choose a projectivity for each actual frame. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Matrix
variable {K L : Type*} [Field K] [Field L]

def standardFrame (K : Type*) [Field K] : Fin 3 ↪ OnePoint K where
  toFun := ![∞,↑(0:K),↑(1:K)]
  inj' := by intro i j h; fin_cases i <;> fin_cases j <;> simp_all

theorem field_frame (f : K →+* L) (i : Fin 3) :
    fieldEmbedding f (standardFrame K i)=standardFrame L i := by
  fin_cases i
  · rfl
  · exact congrArg OnePoint.some (map_zero f)
  · exact congrArg OnePoint.some (map_one f)

variable [DecidableEq L]
theorem realize_frame (j : Fin 3 ↪ OnePoint L) :
    ∃ g : GL (Fin 2) L,∀ i,g • standardFrame L i=j i := by
  obtain ⟨g,a,b,c⟩ := Sublines.exists_frame (j.injective.ne (by decide : (0:Fin 3)≠1))
    (j.injective.ne (by decide : (0:Fin 3)≠2)) (j.injective.ne (by decide : (1:Fin 3)≠2))
  exact ⟨g,fun i ↦ by fin_cases i; exacts [a,b,c]⟩

noncomputable def frameChart (j : Fin 3 ↪ OnePoint L) : GL (Fin 2) L := (realize_frame j).choose

theorem frameChart_apply (j : Fin 3 ↪ OnePoint L) (i : Fin 3) :
    frameChart j • standardFrame L i=j i := (realize_frame j).choose_spec i

noncomputable def framedEmbedding (j : Fin 3 ↪ OnePoint L) (f : K →+* L) : OnePoint K ↪ OnePoint L :=
  (fieldEmbedding f).trans (MulAction.toPerm (frameChart j)).toEmbedding

theorem framed_images (j : Fin 3 ↪ OnePoint L) (f : K →+* L) :
    (standardFrame K).trans (framedEmbedding j f)=j := by
  ext i
  change frameChart j • fieldEmbedding f (standardFrame K i)=j i
  rw [field_frame,frameChart_apply]

theorem framed_injective :
    Function.Injective (fun a : (Fin 3 ↪ OnePoint L) × (K →+* L) ↦ framedEmbedding a.1 a.2) := by
  rintro ⟨j,f⟩ ⟨k,h⟩ eq
  have frames := congrArg (fun u : OnePoint K ↪ OnePoint L ↦ (standardFrame K).trans u) eq
  change (standardFrame K).trans (framedEmbedding j f)=(standardFrame K).trans (framedEmbedding k h) at frames
  rw [framed_images,framed_images] at frames
  subst k
  suffices f=h by simp [this]
  ext x
  have at' := congrArg (fun u : OnePoint K ↪ OnePoint L ↦ u (↑x)) eq
  exact coe_eq_coe.mp (MulAction.injective (frameChart j) at')

#print axioms standardFrame
#print axioms field_frame
#print axioms realize_frame
#print axioms frameChart
#print axioms frameChart_apply
#print axioms framedEmbedding
#print axioms framed_images
#print axioms framed_injective
end Erdos722.SublineEmbeddings
