import Mathlib

/-! Choice of the number of auxiliary points in the determinant estimate. -/
namespace CunninghamChain.JonesDiscriminant

private theorem square_log_aux {n : ℕ} (h : 8 ≤ n) : (n+2)^2 ≤ 2^n := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ 2 n]
    nlinarith [Nat.mul_le_mul_left n hn]

private theorem log_scale {d H : ℕ} (hH : 1 ≤ H) (size : (512*H^2)^2 ≤ d) :
    512*H^2*(Nat.log 2 d+2) ≤ d := by
  have h : 256 ≤ d := by
    have b : 1 ≤ H^2 := Nat.one_le_pow _ _ hH
    nlinarith [Nat.mul_self_le_mul_self (show 512 ≤ 512*H^2 by omega)]
  have a : 8 ≤ Nat.log 2 d := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h
  have b := (square_log_aux a).trans (Nat.pow_log_le_self 2 (by omega))
  rcases le_total (512*H^2) (Nat.log 2 d+2) with l|r
  · exact (Nat.mul_le_mul_right _ l).trans (by simpa [sq] using b)
  · exact (Nat.mul_le_mul_left _ r).trans (by simpa [sq] using size)

theorem degree_from_certificate {H d j T : ℕ} (hH : 1 ≤ H) (hT : 0 < T)
    (size : (512*H^2)^2 ≤ d) (slope : 256*H^2*T ≤ j)
    (cert : ∀ k : ℕ, 0 < k →
      j*k*T ≤ j*k*d + j*(d+2*k^2+(d+k)*(Nat.log 2 (d+k)+1)) + T*(d+k)*d) :
    H*T ≤ (H+1)*d := by
  let k := d/(16*H)
  let L := Nat.log 2 (d+k)+1
  have lg := log_scale hH size
  have div : k*(16*H) ≤ d := Nat.div_mul_le_self ..
  have rem : d < (k+1)*(16*H) := by
    have h := @Nat.lt_div_mul_add d (16*H) (by positivity)
    change d < d/(16*H)*(16*H)+16*H at h
    dsimp [k]; nlinarith only [h]
  have h16 : 16*H ≤ d := by nlinarith [Nat.mul_le_mul_right (Nat.log 2 d+2) (show H ≤ H^2 by nlinarith [Nat.mul_le_mul_left H hH])]
  have hk : 0 < k := Nat.div_pos h16 (by positivity)
  have kd : k ≤ d := Nat.div_le_self ..
  have upper : d ≤ 32*H*k := by nlinarith [Nat.mul_le_mul_left (16*H) (show 1 ≤ k by omega)]
  have l : L ≤ Nat.log 2 d+2 := by
    have m := Nat.log_mono_right (b:=2) (show d+k ≤ d*2 by omega)
    rw [Nat.log_mul_base (by decide) (by omega)] at m
    dsimp [L]; omega
  have base : 4*H*(1+2*L) ≤ k := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0<16*H)).mpr
    have a := Nat.mul_le_mul_left (512*H^2) l
    have h1 : 1 ≤ Nat.log 2 d+2 := by omega
    have b := Nat.mul_le_mul_left (64*H^2) h1
    nlinarith only [lg,a,b]
  have e1 : 4*H*(d+(d+k)*L) ≤ d*k := by
    have l1 := Nat.mul_le_mul_right L kd
    nlinarith only [Nat.mul_le_mul_left d base,Nat.mul_le_mul_left (4*H) l1]
  have e2 : 8*H*k^2 ≤ d*k := by nlinarith only [Nat.mul_le_mul_right k div]
  have e3 : 2*H*T*(d+k)*d ≤ j*k*d := by
    have b := Nat.mul_le_mul_left (4*H*T) upper
    have a := Nat.mul_le_mul_right k slope
    have c := Nat.mul_le_mul_left (2*H*T) kd
    have g : 2*H*T*(d+k) ≤ j*k := by nlinarith only [b,a,c]
    exact Nat.mul_le_mul_right d g
  have c := cert k hk
  change j*k*T ≤ j*k*d + j*(d+2*k^2+(d+k)*L) + T*(d+k)*d at c
  have jm : 0 < j := lt_of_lt_of_le (by positivity) slope
  apply Nat.le_of_mul_le_mul_left (c:=2*j*k) _ (by positivity)
  nlinarith only [Nat.mul_le_mul_left (2*H) c,Nat.mul_le_mul_left j e1,
    Nat.mul_le_mul_left j e2,e3]

#print axioms degree_from_certificate
end CunninghamChain.JonesDiscriminant
