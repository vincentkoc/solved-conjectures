import Green53PolynomialHittingSpace
import Green53PolynomialFibreIndicators

/-! # Every translate of one small subspace realizes the full image of a polynomial map -/

open scoped Pointwise

open Finset Green53PolynomialColours
open scoped Classical
namespace Green53CommonShiftSpace

local notation "F" => ZMod 2
variable {U : Type*} [AddCommGroup U] [Module F U] [Fintype U]

theorem common_coset_image {d k : ℕ} (f : U → Fin d → F) (deg : ∀ i,Degree k (fun x => f x i)) :
    ∃ T : Submodule F U, Module.finrank F T ≤ (k+1)*d ∧
      ∀ x y, y∈Set.range f → ∃ u∈T, f (x+u)=y := by
  classical
  let Y := ↥(Set.range f)
  letI : Fintype Y := Fintype.ofFinite _
  let g := fun y : Y => fibre_indicator f y.val
  have dg (y : Y) : Degree (k*d) (g y) := fibre_indicator_degree f deg y.val
  have hit (y : Y) : ∃ x,g y x≠0 := by
    obtain ⟨x,hx⟩ := y.property
    exact ⟨x,(fibre_indicator_nonzero ..).mpr hx⟩
  have size : Fintype.card Y ≤ 2^d := by
    simpa [Y] using (Fintype.card_le_of_injective (fun y : Y => y.val) Subtype.val_injective)
  have total : (∑ _i : Y,(2^(k*d)-1)) < 2^((k+1)*d) := by
    rw [sum_const,card_univ,smul_eq_mul,Nat.add_mul,one_mul,pow_add,mul_comm (2^(k*d))]
    apply (Nat.mul_le_mul_right _ size).trans_lt
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos d)
  obtain ⟨T,dim,cover⟩ := degree_subspace _ g (fun _ => k*d) dg hit total
  refine ⟨T,dim,fun x y hy => ?_⟩
  obtain ⟨u,hu,h⟩ := cover ⟨y,hy⟩ x
  exact ⟨u,hu,(fibre_indicator_nonzero ..).mp h⟩

end Green53CommonShiftSpace

#print axioms Green53CommonShiftSpace.common_coset_image
