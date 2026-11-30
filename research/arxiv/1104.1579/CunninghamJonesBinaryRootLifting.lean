import CunninghamJonesResidueRootWitnesses
import CunninghamJonesWildFactorBound

/-! A root of the limiting polynomial above each binary irreducible divisor. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial
open scoped Polynomial Classical
noncomputable section

def residueLift (g : Binary) : ℤ[X] :=
  (Polynomial.map_surjective (f:=reduction 1) (ZMod.ringHom_surjective _) g).choose

theorem residueLift_spec (g : Binary) : (residueLift g).map (reduction 1)=g :=
  (Polynomial.map_surjective (f:=reduction 1) (ZMod.ringHom_surjective _) g).choose_spec

theorem padded_common_factor {F G g : Binary} (nz : F≠0) (factor : Irreducible g)
    (left : g∣F) (right : g∣G) {m n : ℕ} (fm : F.natDegree ≤ m) (gn : G.natDegree ≤ n) :
    F.resultant G m n=0 := by
  have zero : F.resultant G=0 := resultant_eq_zero_iff.mpr ⟨Or.inl nz,
    fun cop => factor.not_isUnit (cop.isUnit_of_dvd' left right)⟩
  obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le fm
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le gn
  rw [ha,hb,resultant_add_left_deg _ _ _ _ _ le_rfl,resultant_add_right_deg _ _ _ _ _ le_rfl,zero]
  ring

theorem integer_model_reduction (j : ℕ) : (limitForm j).map (reduction 1)=(X*(X^j-1):Binary) := by
  have two : (2:Binary)=0 := CharP.cast_eq_zero Binary 2
  have three : (3:Binary)=1 := by linear_combination two
  change (limitForm j).map (Int.castRingHom (ZMod 2))=_
  simp [limitForm,pow_succ,two,three]
  ring

theorem root_above_binary_factor {j : ℕ} (hj : 0<j) {g : Binary} (irr : Irreducible g)
    (div : g∣X*(X^j-1)) :
    ∃ z∈(model j).roots, ‖atRoot z (residueLift g)‖<1 := by
  let W := residueLift g
  have red : W.map (reduction 1)=g := residueLift_spec g
  let F : Binary := X*(X^j-1)
  have nz : (X^j-1:Binary)≠0 := by simpa using X_pow_sub_C_ne_zero hj (1:ZMod 2)
  have size : F.natDegree≤j+1 := by
    dsimp [F]
    rw [natDegree_X_mul nz]
    simpa using (natDegree_X_pow_sub_C (n:=j) (r:=(1:ZMod 2))).le
  have liftSize : g.natDegree≤W.natDegree := red ▸ (natDegree_map_le : (W.map (reduction 1)).natDegree≤_)
  have zero := padded_common_factor (F:=F) (mul_ne_zero X_ne_zero nz) irr div (dvd_refl _) size liftSize
  apply small_value_of_even_resultant hj
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp
  change (reduction 1) ((limitForm j).resultant W (j+1) W.natDegree)=0
  rw [←resultant_map_map,integer_model_reduction,red]
  exact zero

#print axioms root_above_binary_factor
end
end CunninghamChain.JonesFactorCounting
