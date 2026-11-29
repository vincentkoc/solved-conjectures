import Green53ImageTranslationPeriods
import Green53QuadraticCoordinatePolar

/-! # Quadratic maps with odd image size depend on a bounded number of linear forms -/

open scoped Pointwise

open Green53CommonShiftSpace Green53PolynomialColours
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup V] [Module F V]

theorem odd_periods_trivial [Fintype V] (S : Set V) (odd : Odd (Nat.card S)) : image_periods S = ⊥ := by
  apply Submodule.finrank_eq_zero.mp
  by_contra! pos
  have p := image_size S
  rw [Module.natCard_eq_pow_finrank (K := F) (V := image_periods S),Nat.card_zmod] at p
  have divides : 2 ∣ 2^(Module.finrank F (image_periods S)) := dvd_pow_self 2 (by omega)
  exact odd.not_two_dvd_nat (p ▸ dvd_mul_of_dvd_left divides _)

theorem aperiodic_image_coordinates {d : ℕ} (f : U → Fin d → F) (deg : ∀ i,Degree 2 (fun x => f x i))
    (trivial : image_periods (Set.range f) = ⊥) :
    ∃ (m : ℕ) (L : U →ₗ[F] (Fin m → F)) (g : (Fin m → F) → Fin d → F),
      m ≤ 3*d^2 ∧ Function.Surjective L ∧ f = g ∘ L := by
  classical
  let B := coordinate_polar f deg
  have quad := coordinate_polar_law f deg
  obtain ⟨R,_,dim⟩ := regular_directions f B quad
  let H := R.directions
  let m := Module.finrank F (U ⧸ H)
  let e : (U ⧸ H) ≃ₗ[F] (Fin m → F) := (Module.finBasis F (U ⧸ H)).equivFun
  let L := e.toLinearMap.comp H.mkQ
  obtain ⟨s,hs⟩ := H.mkQ_surjective.hasRightInverse
  refine ⟨m,L,fun y => f (s (e.symm y)),?_,e.surjective.comp H.mkQ_surjective,?_⟩
  · have hd := H.finrank_quotient_add_finrank
    change Module.finrank F U ≤ Module.finrank F H + 3*d^2 at dim
    dsimp only [m]
    omega
  · funext x
    change f x = f (s (e.symm (e (H.mkQ x))))
    rw [e.symm_apply_apply]
    have h : s (H.mkQ x)-x ∈ H := (Submodule.Quotient.eq H).mp (hs (H.mkQ x))
    have z := derivative_in_periods f B quad R _ h x
    rw [add_sub_cancel,trivial] at z
    have zz : f x + f (s (H.mkQ x))=0 := z
    apply sub_eq_zero.mp
    simpa only [ZModModule.sub_eq_add] using zz


theorem odd_image_coordinates {d : ℕ} (f : U → Fin d → F) (deg : ∀ i,Degree 2 (fun x => f x i))
    (odd : Odd (Nat.card (Set.range f))) :
    ∃ (m : ℕ) (L : U →ₗ[F] (Fin m → F)) (g : (Fin m → F) → Fin d → F),
      m ≤ 3*d^2 ∧ Function.Surjective L ∧ f = g ∘ L :=
  aperiodic_image_coordinates f deg (odd_periods_trivial _ odd)

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.odd_periods_trivial
#print axioms Green53QuadraticProfiles.aperiodic_image_coordinates
#print axioms Green53QuadraticProfiles.odd_image_coordinates
