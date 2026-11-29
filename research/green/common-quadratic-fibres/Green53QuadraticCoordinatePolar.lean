import Green53QuadraticPolarDegree

/-! # Polarization from the additive degree of the coordinate functions -/

open scoped Pointwise

open Green53PolynomialColours Green52CubicPolar
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U]

def second_difference (f : U → F) (a b : U) := fwdDiff b (fwdDiff a f) 0

theorem second_symmetric (f : U → F) (a b : U) :
    second_difference f a b = second_difference f b a := by
  simp only [second_difference,fwdDiff,zero_add,add_comm a b]
  abel

theorem second_add (f : U → F) (deg : Degree 2 f) (a b c : U) :
    second_difference f a (b+c) = second_difference f a b + second_difference f a c := by
  have h := deg a c b
  change fwdDiff c (fwdDiff a f) b = second_difference f a c at h
  rw [← h]
  simp only [second_difference,fwdDiff,zero_add]
  abel

def coordinate_polar {d : ℕ} (f : U → Fin d → F) (deg : ∀ i, Degree 2 (fun x => f x i)) :
    U →ₗ[F] U →ₗ[F] (Fin d → F) :=
  linearize (fun a => linearize (fun b i => second_difference (fun x => f x i) a b)
    (fun b c => funext (fun i => second_add _ (deg i) a b c))) (by
    intro a b
    ext x i
    change second_difference _ (a+b) x = second_difference _ a x + second_difference _ b x
    rw [second_symmetric _ (a+b) x,second_add _ (deg i),second_symmetric _ x a,second_symmetric _ x b])

theorem coordinate_polar_law {d : ℕ} (f : U → Fin d → F) (deg : ∀ i, Degree 2 (fun x => f x i)) (a x : U) :
    f x + f (x+a) = coordinate_polar f deg a x + (f 0 + f a) := by
  funext i
  change f x i + f (x+a) i = second_difference (fun z => f z i) a x + (f 0 i + f a i)
  simp only [second_difference,fwdDiff,zero_add]
  exact (show ∀ u v w z : F, u+v = (v-u-(z-w))+(w+z) from by decide) _ _ _ _

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.second_difference
#print axioms Green53CommonShiftSpace.second_symmetric
#print axioms Green53CommonShiftSpace.second_add
#print axioms Green53CommonShiftSpace.coordinate_polar
#print axioms Green53CommonShiftSpace.coordinate_polar_law
