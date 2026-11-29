import CunninghamJonesAuxiliaryResultant

/-! Integer inequalities for a Jones factor of degree at most a 1/t proportion. -/
namespace CunninghamChain.JonesAuxiliary
open Polynomial
open scoped Polynomial

private theorem margin {t : ℕ} (ht : 11 ≤ t) :
    8 * (72 * (jonesConstant t)^12) ≤ 5 * (2^t)^12 := by
  let m := jonesConstant t
  have sz : 2048 ≤ 2^t := Nat.pow_le_pow_right (by decide : 0 < 2) ht
  have small : 100*m ≤ 67*2^t := by dsimp [m,jonesConstant]; omega
  have powers := Nat.pow_le_pow_left small 12
  rw [mul_pow,mul_pow] at powers
  have cert : 8*72*67^12 ≤ 5*100^12 := by decide +kernel
  have H : 100^12 * (8*(72*m^12)) ≤ 100^12 * (5*(2^t)^12) := calc
    _ = (8*72)*(100^12*m^12) := by ac_rfl
    _ ≤ (8*72)*(67^12*(2^t)^12) := Nat.mul_le_mul_left _ powers
    _ = (8*72*67^12)*(2^t)^12 := by ac_rfl
    _ ≤ (5*100^12)*(2^t)^12 := Nat.mul_le_mul_right _ cert
    _ = _ := by ac_rfl
  exact Nat.le_of_mul_le_mul_left H (by decide)

theorem small_factor_restrictions {t b e c : ℕ} (ht : 11 ≤ t) (hb : 11 ≤ b)
    (he : e ≤ b) (hc : 2 ≤ c)
    (bound : (c^(t*b+1))^12 ≤ (72*(jonesConstant t)^12)^e * c^79) :
    c=2 ∧ b<100 := by
  let K := 72*(jonesConstant t)^12
  have pos : 0 < K := by
    have := Nat.pow_le_pow_right (by decide : 0<2) ht
    have hm : 0 < jonesConstant t := by unfold jonesConstant;omega
    dsimp [K]; positivity
  have prod : 121 ≤ t*b := by simpa using Nat.mul_le_mul ht hb
  let d := 12*(t*b)-67
  have ex : (t*b+1)*12 = d+79 := by dsimp [d];omega
  rw [←pow_mul,ex,pow_add] at bound
  have H : c^d ≤ K^b :=
    (Nat.le_of_mul_le_mul_right bound (by positivity)).trans (Nat.pow_le_pow_right pos he)
  have small := margin ht
  change 8*K ≤ 5*(2^t)^12 at small
  have kcap : K ≤ 2^(12*t) := by rw [mul_comm 12 t,pow_mul];omega
  have ecap : K^b ≤ 2^(12*(t*b)) := by
    rw [←Nat.mul_assoc,pow_mul]
    exact Nat.pow_le_pow_left kcap b
  have three : c ≤ 2 := by
    by_contra! h
    have eight : (2:ℕ)^12 ≤ 3^8 := by decide
    have p := Nat.pow_le_pow_left eight (t*b)
    rw [←pow_mul,←pow_mul] at p
    have lt : 8*(t*b) < d := by dsimp [d];omega
    exact (not_lt_of_ge ((Nat.pow_le_pow_left h d).trans (H.trans ecap)))
      (p.trans_lt (Nat.pow_lt_pow_right (by decide : 1<3) lt))
  have eq : c=2 := by omega
  subst c
  refine ⟨rfl,?_⟩
  by_contra! many
  have big := Nat.pow_le_pow_left small b
  rw [mul_pow 8 K,mul_pow 5 ((2^t)^12),←pow_mul,←pow_mul] at big
  have pair := (Nat.mul_le_mul_left (8^b) H).trans big
  have ex' : t*(12*b)=d+67 := by dsimp [d];rw [show t*(12*b)=12*(t*b) by ring];omega
  rw [ex',pow_add] at pair
  have pair' : 8^b*2^d ≤ (5^b*2^67)*2^d := by
    simpa only [mul_assoc,mul_comm,mul_left_comm] using pair
  have cut := Nat.le_of_mul_le_mul_right pair' (by positivity)
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le many
  rw [hn,pow_add,pow_add] at cut
  have c₀ : (5:ℕ)^100*2^67 < 8^100 := by decide +kernel
  have c₁ := Nat.mul_lt_mul_of_pos_right c₀ (by positivity : 0<5^n)
  have c₂ := Nat.mul_le_mul_left (8^100) (Nat.pow_le_pow_left (by decide : 5≤8) n)
  exact (not_lt_of_ge cut) (by simpa only [mul_assoc,mul_comm,mul_left_comm] using c₁.trans_le c₂)

#print axioms small_factor_restrictions
end CunninghamChain.JonesAuxiliary
