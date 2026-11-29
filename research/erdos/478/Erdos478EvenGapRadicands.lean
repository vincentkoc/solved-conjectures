import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The radicands of the two-point fibres for even factorial gaps. -/
namespace Erdos478.EvenGapRadicand
open Finset

def oddProduct (r : ℕ) := ∏ i∈range r, (2*i+1)
def radicand (r : ℕ) := (oddProduct r)^2 + 4^r

theorem oddProduct_succ (r : ℕ) : oddProduct (r+1)=oddProduct r*(2*r+1) := by
  simp [oddProduct,prod_range_succ]

theorem power_le_double_product {r : ℕ} (hr : 5≤r) : 4^r≤2*oddProduct r := by
  induction r,hr using Nat.le_induction with
  | base => decide +kernel
  | succ r hr ih =>
    rw [pow_succ,oddProduct_succ]
    calc
      _ ≤ (2*oddProduct r)*4 := Nat.mul_le_mul_right _ ih
      _ ≤ (2*oddProduct r)*(2*r+1) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring

theorem not_square {r : ℕ} (hr : 5≤r) : ¬IsSquare (radicand r) := by
  rintro ⟨a,ha⟩
  have lo : (oddProduct r)^2 < radicand r := by
    unfold radicand
    have h : 0<4^r := by positivity
    omega
  have hi : radicand r < (oddProduct r+1)^2 := by
    unfold radicand
    nlinarith only [power_le_double_product hr]
  by_cases h : a≤oddProduct r
  · have h' := Nat.mul_self_le_mul_self h
    rw [ha,pow_two] at lo
    omega
  · have h' := Nat.mul_self_le_mul_self (by omega : oddProduct r+1≤a)
    rw [ha,pow_two] at hi
    omega

private theorem prod_mod_two (r : ℕ) : oddProduct r%2=1 := by
  induction r with
  | zero => decide +kernel
  | succ r ih =>
    rw [oddProduct_succ,Nat.mul_mod]
    simp [Nat.add_mod,ih]

theorem large_prime_factor {r p : ℕ} (hr : 0<r) (hp : p.Prime) (div : p∣radicand r) : 2*r<p := by
  have ne : p≠2 := by
    rintro rfl
    obtain ⟨s,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have bad := Nat.mod_eq_zero_of_dvd div
    unfold radicand at bad
    rw [pow_two,pow_succ,Nat.add_mod] at bad
    simp [Nat.mul_mod,prod_mod_two] at bad
  by_contra! small
  obtain ⟨i,hi⟩ := hp.odd_of_ne_two ne
  have divProd : p ∣ oddProduct r := by
    rw [show p=2*i+1 by omega]
    exact dvd_prod_of_mem (f:=fun j : ℕ => 2*j+1) (mem_range.mpr (by omega : i<r))
  have d := (Nat.dvd_add_right (dvd_pow divProd (by decide : 2≠0))).mp div
  have four : p∣4 := hp.dvd_of_dvd_pow d
  have two : p∣2 := (hp.dvd_mul.mp (show p∣2*2 from four)).elim id id
  rcases (Nat.dvd_prime Nat.prime_two).mp two with h|h
  · exact hp.ne_one h
  · exact ne h

theorem radicand_pos (r : ℕ) : 0<radicand r := by
  unfold radicand
  positivity

theorem coprime_of_spaced {r s : ℕ} (hs : 0<s) (h : radicand r ≤ 2*s) :
    (radicand r).Coprime (radicand s) := by
  apply Nat.coprime_of_dvd
  intro p hp d hd
  have lo := large_prime_factor hs hp hd
  have hi := Nat.le_of_dvd (radicand_pos r) d
  omega

theorem distinct_squareclasses {r s : ℕ} (hr : 5≤r) (hs : 0<s) (h : radicand r≤2*s) :
    ¬IsSquare ((radicand r:ℚ)/(radicand s:ℚ)) := by
  intro sq
  have q := (Rat.isSquare_iff.mp sq).1
  rw [← Int.cast_natCast (radicand r),← Int.cast_natCast (radicand s),
    Rat.num_div_eq_of_coprime] at q
  · exact not_square hr (Int.isSquare_natCast_iff.mp q)
  · exact_mod_cast radicand_pos s
  · simpa using coprime_of_spaced hs h

#print axioms distinct_squareclasses
#print axioms large_prime_factor
#print axioms not_square
end Erdos478.EvenGapRadicand
