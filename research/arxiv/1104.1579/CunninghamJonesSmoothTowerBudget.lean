import CunninghamJonesSmoothDegreeBoxes
import CunninghamJonesLogarithmicBudget
import Mathlib.FieldTheory.Finite.Basic

/-! The exponent box for a fixed odd support grows as a root of the logarithm of the parameter. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Filter
open scoped Classical Topology
noncomputable section

def towerCost (D : ℕ) := 16+4*D+(2^D.totient-1)*D.divisors.card

private theorem degree_price (D E : ℕ) : D^E+2≤2^(D*E+2) := by
  have h : D^E≤2^(D*E) := by rw [pow_mul];exact Nat.pow_le_pow_left D.lt_two_pow_self.le _
  rw [pow_add]
  have p : 0<2^(D*E) := by positivity
  omega

theorem tower_exponential_bound {D : ℕ} (big : 1<D) (odd : Odd D) (E T : ℕ) :
    (towerPairs D E T).card≤(Nat.log 2 T+1)*2^(towerCost D*(E+1)^D.primeFactors.card) := by
  have hd : 0<D := by omega
  have hp : 0<D.primeFactors.card := card_pos.mpr (Nat.nonempty_primeFactors.mpr big)
  have cover := (Nat.ModEq.pow_totient odd.coprime_two_left).symm.dvd'
  have count := tower_count (D:=D) (E:=E) hd odd (Nat.totient_pos.mpr hd) cover T
  let Y := (E+1)^D.primeFactors.card
  let H := (2^D.totient-1)*D.divisors.card
  let L := Nat.log 2 T+1
  have ey : E+1≤Y := Nat.le_self_pow hp.ne' _
  have one : 1≤Y := by omega
  have price : 7+(D*E+2)*4+(1+H*Y)≤towerCost D*Y := by
    change _≤(16+4*D+H)*Y
    nlinarith only [Nat.mul_le_mul_left 16 one,Nat.mul_le_mul_left (4*D) (show E≤Y by omega)]
  apply count.trans
  change 72*L*(D^E+2)^4*2^(1+H*Y)≤L*2^(towerCost D*Y)
  calc _ ≤ 2^7*L*(2^(D*E+2))^4*2^(1+H*Y) := by gcongr;norm_num;exact degree_price D E
       _ = L*2^(7+(D*E+2)*4+(1+H*Y)) := by rw [←pow_mul,pow_add,pow_add];ring
       _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) price)

theorem smooth_box_subpower {D n : ℕ} (big : 1<D) (odd : Odd D) :
    ∀ᶠ T : ℕ in atTop, ∀ E : ℕ, 2*n*towerCost D*(E+1)^D.primeFactors.card≤Nat.log 2 T →
      (towerPairs D E T).card^n≤T := by
  filter_upwards [log_payment 1 (2*n),eventually_ge_atTop (1:ℕ)] with T payment tp
  intro E budget
  let A := towerCost D*(E+1)^D.primeFactors.card
  have cash : (Nat.log 2 T+1)^(2*n)≤T := by simpa using payment
  have dyadic : (2^A)^(2*n)≤T := by
    rw [←pow_mul]
    apply (Nat.pow_le_pow_right (by decide) _).trans (Nat.pow_log_le_self 2 (by omega))
    simpa [A,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using budget
  have h := Nat.pow_le_pow_left (tower_exponential_bound big odd E T) (2*n)
  rw [mul_pow] at h
  have total := h.trans (Nat.mul_le_mul cash dyadic)
  rw [show 2*n=n*2 by omega,pow_mul,←sq] at total
  exact (Nat.pow_le_pow_iff_left (by decide : 2≠0)).mp total

#print axioms tower_exponential_bound
#print axioms smooth_box_subpower
end
end CunninghamChain.JonesFactorCounting
