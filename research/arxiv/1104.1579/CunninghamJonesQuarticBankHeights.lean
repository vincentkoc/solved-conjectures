import CunninghamJonesQuarticBankAtoms
import CunninghamJonesMixedShiftCutoff

/-! Coefficient and integer evaluation bounds uniform in all selected quartic shifts. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset JonesEffectiveSquareGaps
open scoped Classical
noncomputable section

def radius (H : ℕ) := 65536*4^H
def budget (H : ℕ) (S : Finset ℕ) := 4^S.card*radius H
def argument (H u : ℕ) := 64*2^H*2^u

theorem single_height (H k : ℕ) : (atom ℕ H k).eval (radius H)≤4*(radius H)^6 := by
  let R := radius H
  let s := shiftScale H k
  have cap : s≤4^H := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have rp : 0<R := by dsimp [R,radius];positivity
  have a : 3708*s≤R := Nat.mul_le_mul (by decide : 3708≤65536) cap
  have b : 5849088*s^2≤R^2 := by
    dsimp [R,radius];rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 2)
  have c : 3204448256*s^3≤R^3 := by
    dsimp [R,radius];rw [mul_pow]
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 3)
  have t1 := Nat.mul_le_mul_right (R^4) (a.trans (by simpa using Nat.pow_le_pow_right rp (by decide : 1≤2)))
  have t2 := Nat.mul_le_mul_right (R^2) (b.trans (Nat.pow_le_pow_right rp (by decide : 2≤4)))
  have t3 := c.trans (Nat.pow_le_pow_right rp (by decide : 3≤6))
  simp only [atom,baseAtom,eval_comp,eval_pow,eval_X,eval_add,eval_mul,eval_C,Nat.cast_id]
  change (R^2)^3+3708*s*(R^2)^2+5849088*s^2*R^2+3204448256*s^3≤4*R^6
  nlinarith only [t1,t2,t3]

theorem bank_height (H : ℕ) (S : Finset ℕ) :
    (bank ℕ H S).eval (radius H)≤4^S.card*(radius H)^(6*S.card) := by
  unfold bank;rw [eval_prod]
  apply (prod_le_prod' (fun k (_ : k∈S) => single_height H k)).trans_eq
  simp [mul_pow,←pow_mul]

theorem deficit_bound (H : ℕ) (S : Finset ℕ) {j : ℕ} (cap : j≤6*S.card) :
    ((bank ℤ H S).coeff (6*S.card-j)).natAbs≤(budget H S)^j := by
  let P := bank ℕ H S
  let D := 6*S.card
  let R := radius H
  let i := D-j
  have deg : P.natDegree=D := (bank_shape ℕ H S).2
  have ci : i+j=D := Nat.sub_add_cancel cap
  have h : P.coeff i*R^i ≤ P.eval R := by
    rw [eval_eq_sum_range]
    apply single_le_sum (f:=fun k => P.coeff k*R^k) (fun _ _ => Nat.zero_le _)
    exact mem_range.mpr (by omega)
  have e : (bank ℤ H S).coeff i=(P.coeff i:ℤ) := by
    rw [←bank_map (Nat.castRingHom ℤ) H S,coeff_map];rfl
  change ((bank ℤ H S).coeff i).natAbs≤_
  rw [e,Int.natAbs_natCast]
  by_cases z : j=0
  · have top : P.coeff i=1 := by
      rw [show i=P.natDegree by omega]
      exact (bank_shape ℕ H S).1
    simp [z,top]
  · have all := h.trans (bank_height H S)
    change P.coeff i*R^i≤4^S.card*R^D at all
    rw [←ci,pow_add,mul_comm (R^i),←mul_assoc] at all
    have rp : 0<R := by dsimp [R,radius];positivity
    have one := Nat.le_of_mul_le_mul_right all (pow_pos rp _)
    unfold budget;rw [mul_pow]
    exact one.trans (Nat.mul_le_mul_right _ (by simpa using (Nat.pow_le_pow_right (pow_pos (by decide : 0<4) S.card) (Nat.one_le_iff_ne_zero.mpr z))))

theorem argument_above {H u : ℕ} {S : Finset ℕ} (ne : S.Nonempty) (inside : ∀ k∈S,k≤H)
    (large : 1024*(H+1)^2≤2*u+1) :
    3*S.card+1≤budget H S ∧ cutoff (budget H S) (3*S.card)<argument H u := by
  have card : S.card≤H+1 := by
    have sub : S⊆range (H+1) := fun k hk => mem_range.mpr (by have := inside k hk;omega)
    simpa using card_le_card sub
  have pos := card_pos.mpr ne
  have r : 4≤radius H := by
    unfold radius
    have := pow_pos (by decide : 0<4) H
    omega
  have h := Nat.mul_le_mul_left (4^S.card) r
  have grow := Nat.lt_pow_self (n:=S.card) (by decide : 1<4)
  have small : 3*S.card+1≤budget H S := by unfold budget;omega
  refine ⟨small,?_⟩
  have budgetBound : budget H S≤2^(20*(H+1)) := by
    unfold budget radius
    rw [show (65536:ℕ)=2^16 by decide,show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have step := JonesMixedShiftFields.cutoff_estimate (L:=H+1) (m:=3*S.card) (by omega) (by omega)
    (by omega : 0<budget H S) (by omega) budgetBound
  have beyond : 331*(H+1)^2<u := by
    have : 0<(H+1)^2 := pow_pos (Nat.succ_pos H) _
    omega
  have diff := Nat.pow_lt_pow_right (by decide : 1<2) beyond
  exact step.trans_lt (diff.trans_le (Nat.le_mul_of_pos_left _ (by positivity : 0<64*2^H)))

#print axioms deficit_bound
#print axioms argument_above
end
end CunninghamChain.JonesQuarticBanks
