import HosoyaCertificateQuartics
import HosoyaDivisorOrderCertificate

/-! A small prime divisor on a certified order class divides a fixed binary quartic. -/
namespace Arxiv.«2211.10788».HalfIndexOrder
noncomputable section

theorem quartic_divisibility (evenHalf fib : Bool) {N H R J d k p : ℕ} (nval : N=H*R+1)
    (split : R=d*J) (pc : p=k*J+1) (div : p∣N)
    (conic : (N:ℤ)∣leading fib*(H:ℤ)^2+middle evenHalf+trailing fib*(R:ℤ)^2) :
    p∣(obstruction evenHalf fib k d).natAbs := by
  let A : ZMod p := leading fib
  let B : ZMod p := middle evenHalf
  let C : ZMod p := trailing fib
  have hc := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (dvd_trans (by exact_mod_cast div) conic)
  push_cast at hc
  change A*(H:ZMod p)^2+B+C*(R:ZMod p)^2=0 at hc
  have hz := (ZMod.natCast_eq_zero_iff N p).mpr div
  rw [nval,split] at hz
  push_cast at hz
  have kp : (k:ZMod p)*J+1=0 := by
    have eq := congrArg (fun n : ℕ => (n:ZMod p)) pc.symm
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,ZMod.natCast_self] using eq
  have dh : (d:ZMod p)*H=k := by linear_combination (d:ZMod p)*H*kp - (k:ZMod p)*hz
  have kr : (k:ZMod p)*R = -(d:ZMod p) := by rw [split,Nat.cast_mul];linear_combination (d:ZMod p)*kp
  apply Int.natCast_dvd_natCast.mp
  apply Int.dvd_natAbs.mpr
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
  unfold obstruction
  push_cast
  change A*(k:ZMod p)^4+B*(k:ZMod p)^2*d^2+C*(d:ZMod p)^4=0
  calc
    _ = A*(k:ZMod p)^2*(d*H:ZMod p)^2+B*(k:ZMod p)^2*d^2+C*(d:ZMod p)^2*(k*R:ZMod p)^2 := by
      rw [dh,kr];ring
    _ = ((d:ZMod p)*k)^2*(A*(H:ZMod p)^2+B+C*(R:ZMod p)^2) := by ring
    _ = 0 := by rw [hc,mul_zero]

theorem small_candidate {N H R J d : ℕ} (nval : N=H*R+1) (hH : 0<H) (hR : 0<R)
    (short : H≤13*R) (split : R=d*J) (pos : 0<J) (cert : HasOrderCertificate N J) (composite : ¬N.Prime) :
    ∃ k : ℕ, 0<k ∧ k<4*d ∧ (k*J+1).Prime ∧ k*J+1∣N ∧ (k*J+1)^2≤N := by
  let p := N.minFac
  have hN : 1<N := by nlinarith [Nat.mul_pos hH hR]
  have pr : p.Prime := Nat.minFac_prime (by omega)
  have div : p∣N := Nat.minFac_dvd N
  have upper : p^2≤N := Nat.minFac_sq_le_self (by omega) composite
  obtain ⟨k,hk⟩ := certificate_dvd_pred pos cert pr div
  have pc : p=k*J+1 := by rw [Nat.mul_comm] at hk;have := pr.one_lt;omega
  have small : p≤4*R := by
    by_contra! tooLarge
    have hi := Nat.pow_le_pow_left (show 4*R+1≤p by omega) 2
    nlinarith only [nval,upper,Nat.mul_le_mul_right R short,hi,hR]
  have bound : k < 4*d := by
    apply Nat.lt_of_mul_lt_mul_right (a:=J)
    rw [Nat.mul_assoc,←split]
    omega
  have kp : 0<k := by by_contra! zero; have := pr.one_lt; simp_all
  exact ⟨k,kp,bound,pc ▸ pr,pc ▸ div,pc ▸ upper⟩

theorem partial_certificate (evenHalf fib : Bool) {N H R J d : ℕ} (nval : N=H*R+1)
    (hH : 0<H) (hR : 0<R) (short : H≤13*R) (split : R=d*J) (pos : 0<J)
    (conic : (N:ℤ)∣leading fib*(H:ℤ)^2+middle evenHalf+trailing fib*(R:ℤ)^2)
    (cut : 2039*d^4≤J) : N.Prime ↔ HasOrderCertificate N J := by
  constructor
  · intro pr
    apply certificate_of_prime pr
    rw [nval,Nat.add_sub_cancel,split]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  · intro cert
    by_contra hn
    obtain ⟨k,kp,size,pr,div,_⟩ := small_candidate nval hH hR short split pos cert hn
    have dz : (d:ℤ)≠0 := by
      have ne : d≠0 := by rintro rfl;simp [split] at hR
      exact_mod_cast ne
    have divides := quartic_divisibility evenHalf fib nval split (p:=k*J+1) rfl div conic
    have le := Nat.le_of_dvd (Int.natAbs_pos.mpr (obstruction_ne_zero evenHalf fib dz)) divides
    have top := obstruction_bound evenHalf fib size.le
    have low := Nat.le_mul_of_pos_left J kp
    omega

#print axioms quartic_divisibility
#print axioms small_candidate
#print axioms partial_certificate
end
end Arxiv.«2211.10788».HalfIndexOrder
