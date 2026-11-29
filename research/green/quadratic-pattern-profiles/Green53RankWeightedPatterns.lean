import Green53TranslatedQuadraticPatterns
import Green53AffineFibreWeights

/-! # Pattern counts with the exact rank of the joint derivative constraints -/

open scoped Pointwise

open Finset Green53CommonShiftSpace
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V ι : Type*} [AddCommGroup U] [Module F U] [Fintype U] [AddCommGroup V] [Module F V]

theorem pattern_at (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a))
    (z : ι → U) (x : U) (y : V) (v : ι → V) (hx : f x=y) :
    (∀ i, f (x+z i)=v i) ↔ polar_tuple B z x = pattern_target f z y v := by
  constructor
  · intro hv
    funext i
    have e := quad (z i) x
    rw [hx,hv i] at e
    exact eq_sub_of_add_eq e.symm
  · intro h i
    have e : B (z i) x = y + v i - (f 0 + f (z i)) := congrFun h i
    have q := quad (z i) x
    rw [hx,e,sub_add_cancel] at q
    exact add_left_cancel q

theorem rank_weighted_pattern {d : ℕ} (f : U → Fin d → F) (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a))
    (z : ι → U) (y : Fin d → F) (v : ι → Fin d → F)
    (hit : ∃ x, f x=y ∧ ∀ i, f (x+z i)=v i) :
    Fintype.card U ≤ (univ.filter (fun x => f x=y ∧ ∀ i, f (x+z i)=v i)).card *
      2^(2*d + Module.finrank F (polar_tuple B z).range) := by
  classical
  have all (x : U) : (f x=y ∧ ∀ i, f (x+z i)=v i) ↔
      (f x=y ∧ polar_tuple B z x=pattern_target f z y v) :=
    and_congr_right (fun hx => pattern_at f B quad z x y v hx)
  obtain ⟨x,hx⟩ := hit
  have h := linear_fibre_count f (quadratic_coordinates f B quad)
    (polar_tuple B z) y (pattern_target f z y v) ⟨x,(all x).mp hx⟩
  simpa only [all] using h

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.pattern_at
#print axioms Green53QuadraticProfiles.rank_weighted_pattern
