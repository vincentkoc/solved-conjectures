import Green53PolynomialFibreIndicators

/-! # Minimum representation weight on a prescribed linear fibre -/

open scoped Pointwise

open Finset Green53PolynomialColours Green53CommonShiftSpace
open scoped Classical
namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V Z : Type*} [AddCommGroup U] [Module F U]
  [AddCommGroup V] [Module F V] [AddCommGroup Z] [Module F Z]

theorem pullback_degree {k : ℕ} {f : U → F} (h : Degree k f) (e : V →ₗ[F] U) :
    Degree k (fun v => f (e v)) := by
  induction k generalizing f with
  | zero => intro x;simpa using h (e x)
  | succ k ih =>
    intro a
    have eq' : fwdDiff a (fun v => f (e v)) = fun v => (fwdDiff (e a) f) (e v) := by
      funext x;simp only [fwdDiff,map_add]
    rw [eq']
    exact ih (h (e a))

theorem kernel_cardinality [Fintype U] (L : U →ₗ[F] Z) :
    Fintype.card U = Fintype.card L.ker * 2^(Module.finrank F L.range) := by
  rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,
    Module.natCard_eq_pow_finrank (K := F) (V := U),
    Module.natCard_eq_pow_finrank (K := F) (V := L.ker),Nat.card_zmod,← pow_add]
  congr 1
  have rk := L.finrank_range_add_finrank_ker
  omega

theorem linear_fibre_count [Fintype U] {d k : ℕ} (f : U → Fin d → F)
    (deg : ∀ i,Degree k (fun x => f x i)) (L : U →ₗ[F] Z) (y : Fin d → F) (b : Z)
    (hit : ∃ x, f x=y ∧ L x=b) :
    Fintype.card U ≤ (univ.filter (fun x => f x=y ∧ L x=b)).card *
      2^(k*d + Module.finrank F L.range) := by
  classical
  obtain ⟨x,hx,hL⟩ := hit
  let g (v : L.ker) := f (v.val+x)
  have dg (i : Fin d) : Degree k (fun v => g v i) :=
    pullback_degree (shift_degree (deg i) x) L.ker.subtype
  have hg : ∃ v, fibre_indicator g y v ≠ 0 :=
    ⟨0,(fibre_indicator_nonzero ..).mpr (by simpa [g] using hx)⟩
  have bound := support_card _ (fibre_indicator_degree g dg y) hg
  let A := univ.filter (fun a => f a=y ∧ L a=b)
  have contain : (univ.filter (fun v => fibre_indicator g y v ≠ 0)).card ≤ A.card := by
    apply card_le_card_of_injOn (fun v : L.ker => v.val+x)
    · intro v hv
      have hf := (fibre_indicator_nonzero ..).mp (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,hf,by rw [map_add,show L v.val=0 from v.property,zero_add,hL]⟩
    · intro v _ w _ e
      exact Subtype.ext (add_right_cancel e)
  rw [kernel_cardinality L,pow_add,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ contain))

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.pullback_degree
#print axioms Green53QuadraticProfiles.kernel_cardinality
#print axioms Green53QuadraticProfiles.linear_fibre_count
