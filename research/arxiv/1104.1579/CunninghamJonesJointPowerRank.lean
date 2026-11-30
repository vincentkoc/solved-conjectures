import CunninghamJonesShiftedParameterBank
import CunninghamJonesCoprimePencils
import CunninghamJonesSplitPowerDegree

/-! The full geometric degree of a Jones shift bank survives every positive power pullback. -/
namespace CunninghamChain.JonesJointFields
open Polynomial JonesMonodromy
noncomputable section
variable {K : Type*} [Field K] [IsAlgClosed K] [CharZero K]

theorem bank_splits_at_zero {n : ℕ} (hn : 1<n) (A : Finset ℕ) :
    ((rationalFibre K 1 (shiftedBank n A)).map (affinePlace 0 1 (by norm_num))).Splits := by
  rw [geometric_bank,pencils,Polynomial.map_prod]
  apply Splits.prod
  intro k _
  rw [pencil_at_place,←rescale_local]
  apply Splits.map
  apply Splits.map
  rw [mul_zero,add_zero]
  exact local_splits_of_regular (geom_shape n).1 (by rw [(geom_shape n).2];omega)
    (zeroFibre_separable (by omega))

omit [IsAlgClosed K] in
theorem bank_power_shape {n d : ℕ} (hn : 1<n) (A : Finset ℕ) (hd : 0<d) :
    let f := rationalFibre K d (shiftedBank n A)
    f.Monic ∧ f.Separable ∧ f.natDegree=A.card*n := by
  have shape := pencil_product_shape (K:=K) hn (b:=(3:K)⁻¹) (by norm_num : -(2/3:K)≠0) A
  rw [←rationalFibre_power _ hd,geometric_bank]
  exact ⟨shape.1.map _,shape.2.1.map,(shape.1.natDegree_map _).trans shape.2.2⟩

theorem bank_power_rank {n d : ℕ} (hn : 1<n) (A : Finset ℕ) (hd : 0<d) :
    Module.finrank (RatFunc K) (rationalFibre K d (shiftedBank n A)).SplittingField=n.factorial^A.card := by
  rw [←rationalFibre_power _ hd,power_rank_of_split_at_zero (bank_power_shape (K:=K) hn A (by decide : 0<1)).1.ne_zero
    (bank_splits_at_zero hn A) hd,geometric_bank]
  exact joint_pencil_degree hn (by norm_num) (zeroFibre_separable (by omega)) A

#print axioms bank_power_shape
#print axioms bank_power_rank
end
end CunninghamChain.JonesJointFields
