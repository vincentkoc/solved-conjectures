import Mathlib

/-! A bounded odd last digit forces the least positive dyadic residue to be large. -/
namespace CunninghamChain.JonesRootLifts
open Polynomial Finset

def digits (a : ℕ → ℕ) (B n : ℕ) : ℤ := ∑ i∈range n,(a i:ℤ)*(-(B:ℤ))^i

theorem truncated_eval (p : ℕ[X]) (B n : ℕ) :
    p.eval₂ (Nat.castRingHom ℤ) (-(B:ℤ)) ≡ digits p.coeff B n [ZMOD (B:ℤ)^n] := by
  let f := p.map (Nat.castRingHom ℤ)
  have size : f.natDegree<n+(f.natDegree+1) := by omega
  rw [eval₂_eq_eval_map]
  change f.eval (-(B:ℤ)) ≡ digits p.coeff B n [ZMOD (B:ℤ)^n]
  rw [eval_eq_sum_range' size,Finset.sum_range_add]
  have co (i : ℕ) : f.coeff i=(p.coeff i:ℤ) := coeff_map ..
  simp only [co,digits]
  apply Int.add_modEq_left_iff.mpr
  apply Finset.dvd_sum
  intro i _
  apply dvd_mul_of_dvd_right
  rw [pow_add]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (show (B:ℤ) ∣ -(B:ℤ) by simp) n) _

private theorem digits_abs {a : ℕ→ℕ} {B n : ℕ} (base : 2≤B)
    (bounds : ∀ i<n,a i<B) : |digits a B n|<(B:ℤ)^n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have prev := ih (fun i hi => bounds i (by omega))
    have last : (a n:ℤ)≤(B:ℤ)-1 := by have := bounds n (by omega);omega
    have p : (0:ℤ)≤(B:ℤ)^n := by positivity
    have eq : digits a B (n+1)=digits a B n+(a n:ℤ)*(-(B:ℤ))^n := Finset.sum_range_succ ..
    rw [eq,pow_succ]
    apply lt_of_le_of_lt (abs_add_le ..)
    rw [abs_mul,abs_pow,abs_neg,abs_of_nonneg (Int.natCast_nonneg _),abs_of_nonneg (Int.natCast_nonneg _)]
    nlinarith only [prev,mul_le_mul_of_nonneg_right last p]

theorem negative_residue {a : ℕ→ℕ} {B n : ℕ} (base : 4≤B) (odd : Odd n)
    (top : 0<a n) (small : ∀ i≤n,4*a i≤B) :
    digits a B (n+1)<0 ∧ -(2*digits a B (n+1))≤(B:ℤ)^(n+1) := by
  have prev := digits_abs (a:=a) (n:=n) (by omega : 2≤B)
    (fun i hi => by have := small i hi.le;omega)
  rw [abs_lt] at prev
  have powpos : (0:ℤ)<(B:ℤ)^n := pow_pos (by omega) _
  have t : (1:ℤ)≤a n := by exact_mod_cast top
  have cap : 2*((a n:ℤ)+1)≤B := by have := small n le_rfl;omega
  have eq : digits a B (n+1)=digits a B n+(a n:ℤ)*(-(B:ℤ))^n := Finset.sum_range_succ ..
  rw [eq,odd.neg_pow,pow_succ]
  constructor
  · nlinarith only [prev.2,mul_le_mul_of_nonneg_right t powpos.le]
  · nlinarith only [prev.1,mul_le_mul_of_nonneg_right cap powpos.le]

theorem positive_lift_bound {a : ℕ→ℕ} {B n y : ℕ} (base : 4≤B) (odd : Odd n)
    (top : 0<a n) (small : ∀ i≤n,4*a i≤B)
    (lift : (y:ℤ) ≡ digits a B (n+1) [ZMOD (B:ℤ)^(n+1)]) : B^(n+1)≤2*y := by
  obtain ⟨neg,size⟩ := negative_residue base odd top small
  have pos : 0<(y:ℤ)-digits a B (n+1) := by omega
  have bound := Int.le_of_dvd pos (Int.modEq_iff_dvd.mp lift.symm)
  have ans : (B:ℤ)^(n+1)≤2*y := by omega
  exact_mod_cast ans

#print axioms truncated_eval
#print axioms negative_residue
#print axioms positive_lift_bound
end CunninghamChain.JonesRootLifts
