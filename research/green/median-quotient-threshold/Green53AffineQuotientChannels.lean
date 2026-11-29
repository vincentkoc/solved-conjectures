import Green53UniformLinearTests

/-! # A family of quotients with a common right inverse -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold
open scoped Classical
local notation "F" => ZMod 2
variable {W : Type*} [AddCommGroup W] [Module F W]

def combine {l : ℕ} (f : Fin l→W) : Cube l→ₗ[F] W :=
  ∑ j,(LinearMap.proj (R:=F) (φ:=fun _ : Fin l => F) j).smulRight (f j)

theorem combine_apply {l : ℕ} (f : Fin l→W) (u : Cube l) : combine f u=∑ j,u j • f j := by
  simp [combine,LinearMap.sum_apply]

theorem combine_column {l : ℕ} (f : Fin l→W) (j : Fin l) : combine f (unit_word j)=f j := by
  simp [combine_apply,unit_word,Pi.single_apply,ite_smul]

def channel {l : ℕ} (f : Fin l→W) : W×Cube l→ₗ[F] W :=
  LinearMap.fst F W (Cube l)+(combine f).comp (LinearMap.snd F W (Cube l))

theorem channel_apply {l : ℕ} (f : Fin l→W) (z : W×Cube l) : channel f z=z.1+combine f z.2 := rfl

theorem channel_onto {l : ℕ} (f : Fin l→W) : Function.Surjective (channel f) := fun y =>
  ⟨(y,0),by simp [channel_apply]⟩

def offset {l : ℕ} (f g : Fin l→W) := combine g-combine f

theorem pair_onto {l : ℕ} (f g : Fin l→W) (full : (offset f g).range=⊤) :
    Function.Surjective ((channel f).prod (channel g)) := by
  rintro ⟨x,y⟩
  obtain ⟨u,eqn⟩ := LinearMap.range_eq_top.mp full (y-x)
  change combine g u-combine f u=y-x at eqn
  refine ⟨(x-combine f u,u),Prod.ext ?_ ?_⟩
  · change x-combine f u+combine f u=x
    abel
  · change x-combine f u+combine g u=y
    calc
      _ = x+(combine g u-combine f u) := by abel
      _ = _ := by rw [eqn]; abel

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.combine
#print axioms Green53MedianQuotientThreshold.combine_apply
#print axioms Green53MedianQuotientThreshold.combine_column
#print axioms Green53MedianQuotientThreshold.channel
#print axioms Green53MedianQuotientThreshold.channel_apply
#print axioms Green53MedianQuotientThreshold.channel_onto
#print axioms Green53MedianQuotientThreshold.offset
#print axioms Green53MedianQuotientThreshold.pair_onto
