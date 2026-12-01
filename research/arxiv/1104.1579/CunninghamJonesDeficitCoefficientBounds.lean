import CunninghamJonesMixedDiscriminantModels

/-! Bounds on individual coefficient deficits of the monic discriminant product. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset
open scoped Classical
noncomputable section

def radius (H : ℕ) := 65536*4^H
def budget (H : ℕ) (S : Finset ℕ) := 3^S.card*radius H

theorem radius_pos (H : ℕ) : 0<radius H := by unfold radius;positivity
theorem scale_le (H k : ℕ) : scale H k≤4^H :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le H (k/2))

theorem single_height (H k : ℕ) :
    (normalAtom ℕ H k).eval (radius H)≤3*(radius H)^(2*weight k) := by
  let R := radius H
  let s := scale H k
  have cap := scale_le H k
  have a : 180*s ≤ R := (Nat.mul_le_mul (by decide) cap : 180*s≤65536*4^H)
  have b : 352*s ≤ R := (Nat.mul_le_mul (by decide) cap : 352*s≤65536*4^H)
  have c : 39168*s^2 ≤ R^2 := by
    dsimp [R,radius]
    rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 2)
  have rp := radius_pos H
  change 0<R at rp
  have sq : R ≤ R^2 := by simpa using (Nat.pow_le_pow_right rp (by decide : 1≤2))
  have quart : R^2 ≤ R^4 := Nat.pow_le_pow_right rp (by decide)
  have prod := Nat.mul_le_mul_right (R^2) (b.trans sq)
  by_cases even : k%2=0
  · simp only [normalAtom,baseAtom,even,if_true,eval_comp,eval_pow,eval_X,eval_add,eval_C,
      Nat.cast_id,weight,Nat.mul_one]
    change R^2+180*s≤3*R^2
    omega
  · simp only [normalAtom,baseAtom,even,if_false,eval_comp,eval_pow,eval_X,eval_add,eval_mul,
      eval_C,Nat.cast_id,weight,Nat.reduceMul]
    change (R^2)^2+352*s*R^2+39168*s^2≤3*R^4
    have eq : (R^2)^2=R^4 := by ring
    rw [eq]
    nlinarith only [prod,c,quart]

theorem bank_height (H : ℕ) (S : Finset ℕ) :
    (bank ℕ H S).eval (radius H) ≤ 3^S.card*(radius H)^(2*halfDegree S) := by
  unfold bank
  rw [eval_prod]
  apply (prod_le_prod' (fun k (_ : k∈S) => single_height H k)).trans_eq
  simp only [prod_mul_distrib,prod_const,Finset.prod_pow_eq_pow_sum,halfDegree,mul_sum]

theorem deficit_bound (H : ℕ) (S : Finset ℕ) {j : ℕ} (cap : j≤2*halfDegree S) :
    ((bank ℤ H S).coeff (2*halfDegree S-j)).natAbs≤(budget H S)^j := by
  let P := bank ℕ H S
  let D := 2*halfDegree S
  let R := radius H
  let i := D-j
  have deg : P.natDegree=D := (bank_shape ℕ H S).2
  have ci : i+j=D := Nat.sub_add_cancel cap
  have h : P.coeff i*R^i ≤ P.eval R := by
    rw [eval_eq_sum_range]
    apply single_le_sum (f:=fun k => P.coeff k*R^k) (fun _ _ => Nat.zero_le _)
    exact mem_range.mpr (by omega)
  have e : (bank ℤ H S).coeff i=(P.coeff i:ℤ) := by
    rw [←bank_map (Nat.castRingHom ℤ) H S,coeff_map]
    rfl
  change ((bank ℤ H S).coeff i).natAbs≤_
  rw [e,Int.natAbs_natCast]
  by_cases z : j=0
  · have top : P.coeff i=1 := by
      have d : i=P.natDegree := by omega
      rw [d]
      exact (bank_shape ℕ H S).1
    simp [z,top]
  · have all := h.trans (bank_height H S)
    change P.coeff i*R^i≤3^S.card*R^D at all
    rw [←ci,pow_add,mul_comm (R^i),←mul_assoc] at all
    have one := Nat.le_of_mul_le_mul_right all (pow_pos (radius_pos H) _)
    unfold budget
    rw [mul_pow]
    apply one.trans
    apply Nat.mul_le_mul_right
    simpa using Nat.pow_le_pow_right (pow_pos (by decide : 0<3) S.card) (Nat.one_le_iff_ne_zero.mpr z)

#print axioms bank_height
#print axioms deficit_bound
end
end CunninghamChain.JonesMixedShiftFields
