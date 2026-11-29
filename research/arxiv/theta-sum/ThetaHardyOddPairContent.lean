import ThetaHardyExceptionalProfiles
import ThetaDivisibleDiagonal

/-! Odd pairs decompose uniquely into an odd common divisor and a primitive odd pair. -/
noncomputable section
open Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyOddPairContent
open ThetaHardyPowerFunction

abbrev O := {n : ℕ // n%2=1}
abbrev P := {z : ℕ × ℕ // primitive z}

lemma positive (a : O) : 0<a.val := by have h := a.property;omega

def expand (w : O × P) : O × O :=
  (⟨w.1.val*w.2.val.1,Nat.odd_iff.mp ((Nat.odd_iff.mpr w.1.property).mul (Nat.odd_iff.mpr w.2.property.1))⟩,
   ⟨w.1.val*w.2.val.2,Nat.odd_iff.mp ((Nat.odd_iff.mpr w.1.property).mul (Nat.odd_iff.mpr w.2.property.2.1))⟩)

lemma odd_quotient {a k : ℕ} (ha : a%2=1) (hk : k ∣ a) : (a/k)%2=1 := by
  have h : Odd ((a/k)*k) := by rw [Nat.div_mul_cancel hk];exact Nat.odd_iff.mpr ha
  exact Nat.odd_iff.mp (Nat.odd_mul.mp h).1

def contract (z : O × O) : O × P :=
  let a := z.1.val
  let b := z.2.val
  let k := a.gcd b
  let h : 0<k := Nat.gcd_pos_of_pos_left _ (positive z.1)
  (⟨k,Nat.odd_iff.mp (Odd.of_dvd_nat (Nat.odd_iff.mpr z.1.property) (Nat.gcd_dvd_left a b))⟩,
   ⟨(a/k,b/k),odd_quotient z.1.property (Nat.gcd_dvd_left ..),
      odd_quotient z.2.property (Nat.gcd_dvd_right ..),Nat.coprime_div_gcd_div_gcd h⟩)

def equiv : O × P ≃ O × O where
  toFun := expand
  invFun := contract
  left_inv := by
    rintro ⟨k,⟨⟨a,b⟩,h⟩⟩
    have hc : a.gcd b=1 := h.2.2
    apply Prod.ext
    · apply Subtype.ext
      simp [expand,contract,Nat.gcd_mul_left,hc]
    · apply Subtype.ext
      apply Prod.ext <;> simp [expand,contract,Nat.gcd_mul_left,hc,Nat.mul_div_cancel_left _ (positive k)]
  right_inv := by
    rintro ⟨a,b⟩
    apply Prod.ext <;> apply Subtype.ext
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
    · exact Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)

#print axioms equiv
end Arxiv.«2501.03234».ThetaHardyOddPairContent
