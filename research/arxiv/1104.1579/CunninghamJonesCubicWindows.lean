import CunninghamJonesCubicResidue

/-! Certificates for all prescribed exponents through one million. -/
namespace CunninghamChain.JonesShiftedFour

/-- A root and the inverse derivative, updated at doubled 2-adic precision. -/
private def liftPair : ℕ → ℤ × ℤ
  | 0 => (1,1)
  | k+1 =>
    let (x,i) := liftPair k
    let m : ℤ := 2^(2^(k+1):ℕ)
    let y := (x-i*(x^3+6*x-11))%m
    (y,(i*(2-(3*y^2+6)*i))%m)

private def cert (e r : ℕ) : Bool :=
  r%2==1 && r<2^e && (r^3+6*r)%(2^e)==11%(2^e) && 9*2^(2*e)+11<r^3

set_option exponentiation.threshold 1048576 in
set_option maxRecDepth 16384 in
private theorem verified : (List.range 20).all (fun k =>
    k<3 || cert (2^k) (liftPair k).1.toNat)=true := by decide

private theorem window {e r t : ℕ} (certificate : cert e r=true) (low : e≤t+1) (high : t+1≤2*e) :
    ¬cubicParameter t := by
  simp only [cert,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at certificate
  obtain ⟨⟨⟨odd,small⟩,root⟩,bound⟩ := certificate
  apply no_cubic_window low (Nat.odd_iff.mpr odd) small root
  have le := Nat.pow_le_pow_right (by decide : 0<2) high
  omega

/-- No generator or integral-point table is required for this interval. -/
theorem cubic_below_two_pow_twenty {t : ℕ} (bound : t<2^20) : cubicParameter t ↔ t=3 := by
  constructor
  · intro h
    by_contra ne
    have ht := h.1
    have ot := h.2.1
    have later : 5≤t := by obtain ⟨k,hk⟩ := ot; omega
    by_cases small : t<8
    · exact window (e:=6) (r:=53) (by decide) (by omega) (by omega) h
    let k := t.log2
    have pos : t≠0 := by omega
    have lower : 2^k≤t := Nat.log2_self_le pos
    have upper : t<2^(k+1) := Nat.lt_log2_self
    have minK : 3≤k := (Nat.le_log2 pos).mpr (by omega)
    have maxK : k<20 := by
      by_contra! large
      have H := Nat.pow_le_pow_right (by decide : 0<2) large
      omega
    have good := List.all_eq_true.mp verified k (List.mem_range.mpr maxK)
    simp only [show ¬k<3 by omega,decide_false,Bool.false_or] at good
    exact window good (by omega) (by rw [pow_succ] at upper; omega) h
  · rintro rfl
    exact ⟨by decide,by decide,2,by decide,by decide⟩

#print axioms cubic_below_two_pow_twenty
end CunninghamChain.JonesShiftedFour
