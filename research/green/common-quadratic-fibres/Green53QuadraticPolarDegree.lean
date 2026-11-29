import Green53PolynomialFibreIndicators

/-! # Degree and representation bounds for the scalar coordinates of a quadratic map -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U]

theorem quadratic_coordinates {d : ℕ} (f : U → Fin d → F) (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) (i : Fin d) :
    Degree 2 (fun x => f x i) := by
  change ∀ a b x,fwdDiff b (fwdDiff a (fun z => f z i)) x=fwdDiff b (fwdDiff a (fun z => f z i)) 0
  have diff (a x : U) : fwdDiff a (fun z => f z i) x=B a x i+(f 0 i+f a i) := by
    have eq' := congrFun (quad a x) i
    rw [fwdDiff]
    simpa [ZModModule.sub_eq_add,add_comm,add_left_comm,add_assoc] using eq'
  intro a b x
  change fwdDiff a (fun z => f z i) (x+b)-fwdDiff a (fun z => f z i) x =
    fwdDiff a (fun z => f z i) (0+b)-fwdDiff a (fun z => f z i) 0
  simp only [diff,map_add,map_zero,Pi.add_apply,Pi.zero_apply,zero_add]
  abel

theorem difference_coordinates {d : ℕ} (f : U → Fin d → F) (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) (a : U) (i : Fin d) :
    Degree 1 (fun x => f (x+a) i-f x i) := quadratic_coordinates f B quad i a

theorem quadratic_pair_count [Fintype U] {d : ℕ} (f : U → Fin d → F) (B : U →ₗ[F] U →ₗ[F] (Fin d → F))
    (quad : ∀ a x,f x+f (x+a)=B a x+(f 0+f a)) (z : U) (y v : Fin d → F)
    (hit : ∃ x,f x=y ∧ f (x+z)=v) :
    Fintype.card U ≤ (univ.filter (fun x => f x=y ∧ f (x+z)=v)).card * 2^(3*d) := by
  classical
  let D := fun x => f (x+z)-f x
  let g := fibre_indicator f y * fibre_indicator D (v-y)
  have eq' (x : U) : g x≠0 ↔ f x=y ∧ f (x+z)=v := by
    simp only [g,Pi.mul_apply,mul_ne_zero_iff,fibre_indicator_nonzero,D]
    constructor
    · rintro ⟨h,k⟩;rw [h] at k;exact ⟨h,sub_left_injective k⟩
    · rintro ⟨h,k⟩;simp [h,k]
  have dg : Degree (3*d) g := by
    have h := degree_mul (fibre_indicator_degree f (quadratic_coordinates f B quad) y)
      (fibre_indicator_degree D (difference_coordinates f B quad z) (v-y))
    convert h using 1 <;> omega
  obtain ⟨x,hx⟩ := hit
  have := support_card g dg ⟨x,(eq' x).mpr hx⟩
  convert this using 2
  exact congrArg card (filter_congr (fun a _ => (eq' a).symm))

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.quadratic_coordinates
#print axioms Green53CommonShiftSpace.difference_coordinates
#print axioms Green53CommonShiftSpace.quadratic_pair_count
