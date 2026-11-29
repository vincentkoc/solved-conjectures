import Green51SystematicQuotient
import Green51FullImageCapacity

/-! # Optimal quotient dimension at Green's affine two-dimensional plateau -/

open Finset Module
open scoped Classical Pointwise
namespace Green51QuotientLifts
local notation "F" => ZMod 2

/-- A family of at least three labels with a two-dimensional maximum attains
the canonical worst-case guarantee at its own density. -/
theorem guarantee_of_two {n : ℕ} (A : Finset (Fin n → F)) (size : 3 ≤ A.card)
    (cap : maxCosetDim F (Fin n → F) (↑(A+A):Set _) = 2) :
    Green51.guaranteedMaxCosetDim n (A.dens:ℝ)=2 := by
  have upper : Green51.guaranteedMaxCosetDim n (A.dens:ℝ) ≤ maxCosetDim F (Fin n → F) (↑(A+A):Set _) :=
    csInf_le (OrderBot.bddBelow _) ⟨A,le_rfl,rfl⟩
  apply le_antisymm (upper.trans cap.le)
  apply Green51SparseBounds.two_above_two_points (by exact_mod_cast A.dens_le_one)
  rw [nnratCast_dens]
  simp only [Fintype.card_pi,Fintype.card_fin,Finset.prod_const,Finset.card_univ,ZMod.card]
  norm_cast
  push_cast
  rw [div_lt_div_iff_of_pos_right (by positivity)]
  exact_mod_cast (show 2<A.card by omega)

/-- One extremal family attains both Green's guarantee and the largest full
linear image allowed by the label count in any ambient binary dimension. -/
theorem sharp_plateau (m : ℕ) (bits : 3 ≤ m) :
    let n := 5*m-3
    let d := 2*m-2
    ∃ (A : Finset (Fin n → F)) (P : (Fin n → F) →ₗ[F] (Fin d → F)),
      A.card=2^m ∧ (A+A).image P=univ ∧
      maxCosetDim F (Fin n → F) (↑(A+A):Set _) = 2 ∧
      Green51.guaranteedMaxCosetDim n (A.dens:ℝ) = 2 ∧
      ∀ (N e : ℕ) (B : Finset (Fin N → F)) (R : (Fin N → F) →ₗ[F] (Fin e → F)),
        B.card=2^m → (B+B).image R=univ → e≤d := by
  obtain ⟨A,P,size,onto,cap⟩ := efficient_axes m bits
  have enough : 3≤A.card := size ▸ (show 3≤2^3 by decide).trans (Nat.pow_le_pow_right (by decide) bits)
  exact ⟨A,P,size,onto,cap,guarantee_of_two A enough cap,fun _ _ B R sz hit =>
    ceiling (by omega) B sz R hit⟩

end Green51QuotientLifts

#print axioms Green51QuotientLifts.guarantee_of_two
#print axioms Green51QuotientLifts.sharp_plateau
