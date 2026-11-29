import Erdos478StartHeightCertificate

/-! # Size of the rational-start certificate at all scales -/
namespace Erdos478.RationalStarts
open Finset Real
noncomputable section

theorem bin_bound (R b k : ℕ) :
    binCert R b k≤(10*R+2)^(32*R) := by
  rw [binCert]
  split
  · rename_i active
    let A := R/(b*k^2)
    have ar : A≤R := Nat.div_le_self ..
    have bk : b*k≤R := (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2≠0) k)).trans active
    have scale : A*(b*k^2)≤R := Nat.div_mul_le_self ..
    have base : 2*(A+2*b*(2*k)+1)≤10*R+2 := by nlinarith only [ar,bk]
    have expo : 2*(A+1)*(2*b)*(2*k)^2≤32*R := by nlinarith only [active,scale]
    exact (box_bound A (2*b) (2*k)).trans
      ((Nat.pow_le_pow_left base _).trans (Nat.pow_le_pow_right (by omega) expo))
  · exact Nat.one_le_pow _ _ (by omega)

theorem hyper_bound (R : ℕ) :
    hyperCert R≤(10*R+2)^(32*R*(Nat.log 2 R+1)^2) := by
  let I := range (Nat.log 2 R+1)
  let N := (10*R+2)^(32*R)
  change (∏ j∈I,∏ k∈I,binCert R (2^j) (2^k))≤_
  calc
    _≤∏ _j∈I,∏ _k∈I,N := prod_le_prod' fun j _ => prod_le_prod' fun k _ => bin_bound R (2^j) (2^k)
    _=_ := by
      simp only [I,N,prod_const,card_range,←pow_mul]
      congr 1
      ring

/-- A uniform cubic-log cost in a larger cutoff. -/
theorem hyper_log {R X : ℕ} (rx : R≤X) (hx : 2≤X) :
    log (hyperCert R)≤(768/(log 2)^2)*(R:ℝ)*(log X)^3 := by
  have x : (2:ℝ)≤X := by exact_mod_cast hx
  have lpos : 0<log (2:ℝ) := log_pos (by norm_num)
  have ll : log 2≤log (X:ℝ) := log_le_log (by norm_num) x
  have xx : 10*(R:ℝ)+2≤(X:ℝ)^6 := by
    have xr : (R:ℝ)≤X := by exact_mod_cast rx
    have five : (2:ℝ)^5≤(X:ℝ)^5 := pow_le_pow_left₀ (by norm_num) x 5
    nlinarith only [mul_le_mul_of_nonneg_right five (by positivity : 0≤(X:ℝ)),x,xr]
  have base := log_le_log (by positivity : 0<10*(R:ℝ)+2) xx
  rw [log_pow] at base
  have p : ((2:ℝ)^Nat.log 2 X)≤X := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : X≠0)
  have l := log_le_log (by positivity : 0<(2:ℝ)^Nat.log 2 X) p
  rw [log_pow] at l
  have jr : ((Nat.log 2 R:ℕ):ℝ)≤Nat.log 2 X := by exact_mod_cast Nat.log_mono_right rx (b:=2)
  have j : ((Nat.log 2 R:ℕ):ℝ)+1≤2*log X/log 2 := by
    rw [le_div_iff₀ lpos];nlinarith only [mul_le_mul_of_nonneg_right jr lpos.le,l,ll]
  have raw := log_le_log (Nat.cast_pos.mpr (hyper_pos R)) (by exact_mod_cast hyper_bound R :
    (hyperCert R:ℝ)≤((10*R+2:ℕ):ℝ)^(32*R*(Nat.log 2 R+1)^2))
  rw [log_pow] at raw
  push_cast at raw base
  apply raw.trans
  calc
    _ ≤ (32*(R:ℝ)*(2*log X/log 2)^2)*(6*log X) := by
      gcongr
      exact log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) R])
    _=_ := by ring

#print axioms bin_bound
#print axioms hyper_bound
#print axioms hyper_log
end
end Erdos478.RationalStarts
