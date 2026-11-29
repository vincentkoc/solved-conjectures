import Green51NineteenSpectrum

/-! # Affine transport of a distinguished one-point section -/
open Finset Green50Downsets Green51TenDimensions
namespace Green51ApexMarker
local notation "F" => ZMod 2
variable {V : Type*} [AddCommGroup V] [Module F V] [DecidableEq V]

def Marked (A : Finset V) (x : V) : Prop :=
  x∈A ∧ ∃ L : F × V →ₗ[F] F,∀ y∈A,L (1,y)=if y=x then 1 else 0

private def lift (g : V ≃ₗ[F] V) (t : V) : F × V →ₗ[F] F × V :=
  let f := LinearMap.fst F F V
  f.prod (g.toLinearMap.comp (LinearMap.snd F F V)+f.smulRight t)

omit [DecidableEq V] in
private theorem at_one (g : V ≃ₗ[F] V) (t x : V) : lift g t (1,x)=(1,g x+t) := by
  simp [lift]

theorem push {A : Finset V} {x : V} (h : Marked A x) (g : V ≃ₗ[F] V) (t : V) :
    Marked (A.image (fun y => g y+t)) (g x+t) := by
  rcases h with ⟨mem,L,law⟩
  refine ⟨mem_image_of_mem _ mem,L.comp (lift g.symm (-g.symm t)),?_⟩
  intro y hy
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
  simp [at_one,law _ ha]

end Green51ApexMarker
#print axioms Green51ApexMarker.push
