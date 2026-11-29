import Mathlib

/-! An effective separation bound for powers of two neighboring natural numbers. -/
namespace CunninghamChain.JonesSlope

private theorem double_step {x K : ℕ} (hp : 0<x) (hk : x≤K) :
    2*x^K ≤ (x+1)^K := by
  have grow := pow_add_mul_le_add_pow (a:=x) (b:=1) (Nat.zero_le _) (Nat.zero_le _) K
  have id : x^(K-1)*x=x^K := by rw [←pow_succ,show K-1+1=K by omega]
  have h := Nat.mul_le_mul_right (x^(K-1)) hk
  rw [Nat.mul_comm x,id] at h
  simp only [Nat.cast_id,mul_one] at grow
  omega

private theorem separated {x y K j s : ℕ} (hp : 0<x) (h : x<y) (k : x≤K)
    (many : K*(s+1)≤j) : x^j*2^s < y^j := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le many
  have step := (double_step hp k).trans (Nat.pow_le_pow_left h K)
  have blocks := Nat.pow_le_pow_left step (s+1)
  rw [mul_pow,←pow_mul,←pow_mul] at blocks
  have residual := Nat.pow_le_pow_left h.le n
  have full := Nat.mul_le_mul blocks residual
  have small := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self s)
  calc
    x^(K*(s+1)+n)*2^s < x^(K*(s+1)+n)*2^(s+1) :=
      Nat.mul_lt_mul_of_pos_left small (pow_pos hp _)
    _ ≤ y^(K*(s+1)+n) := by
      simpa only [pow_add,mul_assoc,mul_left_comm,mul_comm] using full

/-- Near equality of exponential growth forces the exact integer base throughout
a band about a positive rational slope. -/
theorem round_base {a b h t j d c : ℕ} (ht : 2≤t) (cp : 0<c)
    (lower : 2^((t-2)*d) ≤ c^(j+1)) (upper : c^j ≤ 2^((t+1)*d))
    (left : a*j ≤ b*t+h) (right : b*t ≤ a*j+h)
    (cut : 2^(a*d)*((h+a+2*b)*d+1) ≤ j) : c^b = 2^(a*d) := by
  let K := 2^(a*d)
  let H := (h+a+2*b)*d
  have Kp : 0<K := Nat.two_pow_pos _
  have Cp := pow_pos cp b
  have l : K^(j+1) ≤ (c^b)^(j+1)*2^H := by
    have ex : a*d*(j+1) ≤ (t-2)*d*b+H := by
      have diff : t=t-2+2 := by omega
      have v : a*(j+1)≤(t-2)*b+(h+a+2*b) := by
        have ll := left
        conv at ll => rhs; rw [diff,Nat.mul_add]
        nlinarith only [ll]
      dsimp [H]
      calc _ = (a*(j+1))*d := by ring
           _ ≤ ((t-2)*b+(h+a+2*b))*d := Nat.mul_le_mul_right d v
           _ = _ := by ring
    have bl := Nat.pow_le_pow_left lower b
    rw [←pow_mul,←pow_mul,Nat.mul_comm (j+1) b,pow_mul c] at bl
    dsimp [K]
    rw [←pow_mul]
    exact (Nat.pow_le_pow_right (by decide : 0<2) ex).trans
      (by rw [pow_add];exact Nat.mul_le_mul_right _ bl)
  have u : (c^b)^j ≤ K^j*2^H := by
    have v : (t+1)*b ≤ a*j+(h+a+2*b) := by nlinarith only [right,Nat.zero_le a,Nat.zero_le b]
    have ex : (t+1)*d*b ≤ a*d*j+H := by
      dsimp [H]
      calc _ = ((t+1)*b)*d := by ring
           _ ≤ (a*j+(h+a+2*b))*d := Nat.mul_le_mul_right d v
           _ = _ := by ring
    have bu := Nat.pow_le_pow_left upper b
    rw [←pow_mul,←pow_mul,Nat.mul_comm j b,pow_mul c] at bu
    dsimp [K]
    rw [←pow_mul 2,←pow_add]
    exact bu.trans (Nat.pow_le_pow_right (by decide : 0<2) ex)
  rcases lt_trichotomy (c^b) K with small|eq|large
  · exact False.elim ((not_lt_of_ge l) (separated Cp small small.le (cut.trans (Nat.le_succ _))))
  · exact eq
  · exact False.elim ((not_lt_of_ge u) (separated Kp large le_rfl cut))

#print axioms round_base
end CunninghamChain.JonesSlope
