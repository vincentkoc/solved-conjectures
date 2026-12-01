import CunninghamJonesQuinticWindowAtoms
import CunninghamJonesMixedShiftCutoff

/-! An explicit coefficient bound for the normalized discriminant bank.
One evaluation of its nonnegative coefficient polynomial controls all
coefficient deficits, uniformly over every selection of shifts. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset JonesEffectiveSquareGaps
open scoped Classical
noncomputable section

def radius (H : ℕ) := 131072*4^H
def budget (H : ℕ) (S : Finset ℕ) := 5^S.card*radius H

theorem single_height (H k : ℕ) : (atom ℕ (scale H k)).eval (radius H)≤5*(radius H)^4 := by
  let R := radius H
  let s := scale H k
  have cap : s≤4^H := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
  have a : 119744*s≤R := Nat.mul_le_mul (by decide : 119744≤131072) cap
  have b : 6903600000*s^2≤R^2 := by
    dsimp [R,radius];rw [mul_pow];exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 2)
  have c : 184280000000000*s^3≤R^3 := by
    dsimp [R,radius];rw [mul_pow];exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 3)
  have d : 1938625000000000000*s^4≤R^4 := by
    dsimp [R,radius];rw [mul_pow];exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left cap 4)
  simp only [atom,eval_pow,eval_add,eval_mul,eval_C,eval_X,Nat.cast_id]
  change R^4+119744*s*R^3+6903600000*s^2*R^2+184280000000000*s^3*R+1938625000000000000*s^4≤5*R^4
  nlinarith only [Nat.mul_le_mul_right (R^3) a,Nat.mul_le_mul_right (R^2) b,Nat.mul_le_mul_right R c,d]

theorem deficit_of_eval (P : ℕ[X]) (mon : P.Monic) {R M : ℕ} (rp : 0<R) (mp : 0<M)
    (bound : P.eval R≤M*R^P.natDegree) {j : ℕ} (le : j≤P.natDegree) :
    P.coeff (P.natDegree-j)≤(M*R)^j := by
  let D := P.natDegree
  let i := D-j
  have eq : i+j=D := Nat.sub_add_cancel le
  have b : P.coeff i*R^i≤P.eval R := by
    rw [eval_eq_sum_range]
    apply single_le_sum (f:=fun k => P.coeff k*R^k) (fun _ _ => Nat.zero_le _)
    exact mem_range.mpr (by dsimp [i,D];omega)
  by_cases zero : j=0
  · simpa [zero] using mon.le
  · have all := b.trans bound
    change P.coeff i*R^i≤M*R^D at all
    rw [←eq,pow_add,mul_comm (R^i),←mul_assoc] at all
    rw [mul_pow]
    exact (Nat.le_of_mul_le_mul_right all (pow_pos rp _)).trans
      (Nat.mul_le_mul_right _ (by simpa using Nat.pow_le_pow_right mp (Nat.one_le_iff_ne_zero.mpr zero)))

theorem coefficient_bound (H : ℕ) (S : Finset ℕ) {j : ℕ} (le : j≤4*S.card) :
    ((bank ℤ H S).coeff (4*S.card-j)).natAbs≤(budget H S)^j := by
  let P := bank ℕ H S
  have h : P.eval (radius H)≤5^S.card*(radius H)^(4*S.card) := by
    unfold P bank;rw [eval_prod]
    apply (prod_le_prod' (fun k (_ : k∈S) => single_height H k)).trans_eq
    simp [mul_pow,←pow_mul]
  have deg := (bank_shape ℕ H S).2
  have e : (bank ℤ H S).coeff (4*S.card-j)=(P.coeff (4*S.card-j):ℤ) := by
    rw [←bank_map (Nat.castRingHom ℤ) H S,coeff_map];rfl
  rw [e,Int.natAbs_natCast]
  exact deg ▸ deficit_of_eval P (bank_shape ℕ H S).1 (by unfold radius;positivity : 0<radius H)
    (pow_pos (by decide : 0<5) _) (deg ▸ h) (deg ▸ le)

theorem above_cutoff {H t : ℕ} {S : Finset ℕ} (ne : S.Nonempty)
    (inside : ∀ k∈S,k≤H) (large : 331*(H+1)^2≤t) :
    2*S.card+1≤budget H S ∧ cutoff (budget H S) (2*S.card)<argument H t := by
  have inc : S⊆range (H+1) := fun k hk => mem_range.mpr (by have := inside k hk;omega)
  have card : S.card≤H+1 := by simpa using card_le_card inc
  have sz : 0<S.card := card_pos.mpr ne
  have gr := Nat.lt_pow_self (n:=S.card) (by decide : 1<5)
  have rad : 4≤radius H := by unfold radius;have := pow_pos (by decide : 0<4) H;omega
  have low := Nat.mul_le_mul_left (5^S.card) rad
  have lower : 2*S.card+1≤budget H S := by unfold budget;omega
  refine ⟨lower,?_⟩
  have ub : budget H S≤2^(20*(H+1)) := by
    calc
      _ ≤ (2^3)^S.card*(2^17*(2^2)^H) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by decide : 5≤2^3) _)
      _ = 2^(3*S.card+(17+2*H)) := by rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have cap := JonesMixedShiftFields.cutoff_estimate (L:=H+1) (m:=2*S.card)
    (by omega) (by omega) (by omega) (by omega) ub
  apply cap.trans_lt
  have mono := Nat.pow_le_pow_right (by decide : 0<2) large
  have mult : 1<50000*4^H := by have := pow_pos (by decide : 0<4) H;omega
  have two : 0<2^t := by positivity
  exact mono.trans_lt (by simpa only [one_mul,argument] using Nat.mul_lt_mul_of_pos_right mult two)

#print axioms coefficient_bound
#print axioms above_cutoff
end
end CunninghamChain.QuinticBanks
