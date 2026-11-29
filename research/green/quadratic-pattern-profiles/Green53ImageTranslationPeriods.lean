import Green53TranslatedQuadraticPatterns

/-! # Translation periods of the image and the dimension of the quotient input -/

open scoped Pointwise

open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [Fintype U]
  [AddCommGroup V] [Module F V]

def image_periods (S : Set V) : Submodule F V where
  carrier := {b | ∀ y ∈ S, y+b ∈ S}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb y hy;rw [← add_assoc];exact hb _ (ha y hy)
  smul_mem' := by
    intro c b h
    rcases (show ∀ z : F, z=0 ∨ z=1 from by decide) c with rfl | rfl <;> simp [h]

theorem saturated_image (S : Set V) :
    S = (image_periods S).mkQ ⁻¹' ((image_periods S).mkQ '' S) := by
  ext x
  constructor
  · intro hx;exact ⟨x,hx,rfl⟩
  · rintro ⟨y,hy,e⟩
    have h : x-y ∈ image_periods S := (Submodule.Quotient.eq _).mp e.symm
    have := h y hy
    simpa only [add_sub_cancel] using this

theorem image_size (S : Set V) : Nat.card S =
    Nat.card (image_periods S) * Nat.card ((image_periods S).mkQ '' S) := by
  let E := image_periods S
  let Y := E.mkQ '' S
  calc Nat.card S = Nat.card (E.mkQ ⁻¹' Y) := congrArg (fun s : Set V => Nat.card s) (saturated_image S)
       _ = Nat.card E * Nat.card Y := by
         rw [← Nat.card_prod]
         exact Nat.card_congr (QuotientAddGroup.preimageMkEquivAddSubgroupProdSet E.toAddSubgroup Y)

theorem derivative_in_periods (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) (R : RegularSpace f B)
    (z : U) (hz : z ∈ R.directions) (x : U) : f x + f (x+z) ∈ image_periods (Set.range f) := by
  intro y hy
  obtain ⟨b,_,shape⟩ := pattern_saturation f B quad R (fun _ : Unit => z) (fun _ => hz) x y hy
  exact ⟨b+z,shape ()⟩

theorem quotient_factor (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) (R : RegularSpace f B) :
    ∃ g : (U ⧸ R.directions) → (V ⧸ image_periods (Set.range f)),
      ∀ x, (image_periods (Set.range f)).mkQ (f x) = g (R.directions.mkQ x) := by
  classical
  let E := image_periods (Set.range f)
  let H := R.directions
  obtain ⟨s,hs⟩ := H.mkQ_surjective.hasRightInverse
  refine ⟨fun y => E.mkQ (f (s y)),fun x => ?_⟩
  have mz : s (H.mkQ x) - x ∈ H := (Submodule.Quotient.eq H).mp (hs (H.mkQ x))
  have p := derivative_in_periods f B quad R _ mz x
  rw [add_sub_cancel] at p
  apply (Submodule.Quotient.eq E).mpr
  simpa only [ZModModule.sub_eq_add] using p

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.image_periods
#print axioms Green53QuadraticProfiles.saturated_image
#print axioms Green53QuadraticProfiles.image_size
#print axioms Green53QuadraticProfiles.derivative_in_periods
#print axioms Green53QuadraticProfiles.quotient_factor
