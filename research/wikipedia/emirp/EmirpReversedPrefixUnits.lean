import EmirpOrientationRectangles

/-! The last digit of a reversed prefix controls its reduced residue class. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

theorem flip_last {v r : ℕ} (bound : v<10^(r+1)) :
    flip (r+1) v % 10=v/10^r := by
  let Q : ℕ := 10^(r+1)
  let x := flip (r+1) v
  let n := Q+x
  have small : x<Q := flip_bound bound
  have lo : Q≤n := Nat.le_add_right _ _
  have hi : n<10^((r+1)+1) := by
    change Q+x<Q*10
    omega
  have rem : n%Q=x := by simp [n,Nat.mod_eq_of_lt small]
  have len := block_length lo hi
  have pref : reverse10 n/10=v := by simpa using (prefix_cell (j:=r+1) (h:=1) len bound).mpr rem
  have lead := reverse_leading lo hi
  have div : 10∣Q := by exact dvd_pow_self _ (by omega)
  have modn : n % 10=x % 10 := by simp [n,Nat.add_mod,Nat.mod_eq_zero_of_dvd div]
  calc
    x%10 = reverse10 n/10^(r+1) := modn.symm.trans lead.symm
    _ = reverse10 n/10/10^r := by rw [Nat.div_div_eq_div_mul,pow_succ']
    _ = v/10^r := by rw [pref]

theorem cell_unit {b r j : ℕ} (digit : b<10) (unit : b.Coprime 10) (small : j<10^r) :
    (flip (r+1) (b*10^r+j)).Coprime (10^(r+1)) := by
  have bd : b*10^r+j<10^(r+1) := by
    rw [pow_succ']
    have := Nat.mul_le_mul_right (10^r) digit
    nlinarith
  have fd := flip_last bd
  have quotient : (b*10^r+j)/10^r=b := by
    rw [mul_comm b _,Nat.mul_add_div (by positivity : 0<10^r),Nat.div_eq_of_lt small,Nat.add_zero]
  rw [quotient] at fd
  apply Nat.Coprime.pow_right
  change Nat.gcd _ 10=1
  rw [Nat.gcd_comm,Nat.gcd_rec,fd]
  exact unit

theorem decimal_totient (r : ℕ) : (10^(r+1):ℕ).totient=4*10^r := by
  induction r with
  | zero => decide
  | succ r ih =>
    let Q : ℕ := 10^(r+1)
    have two : 2∣Q := dvd_trans (by decide : 2∣10) (dvd_pow_self _ (by omega))
    have five : 5∣2*Q := dvd_mul_of_dvd_right
      (dvd_trans (by decide : 5∣10) (dvd_pow_self _ (by omega))) _
    rw [pow_succ' 10 (r+1),show 10*10^(r+1)=5*(2*Q) by dsimp [Q]; ring,
      Nat.totient_mul_of_prime_of_dvd (by decide : Nat.Prime 5) five,
      Nat.totient_mul_of_prime_of_dvd Nat.prime_two two]
    change 5*(2*(10^(r+1):ℕ).totient)=_
    rw [ih,pow_succ 10 r]
    ring

#print axioms Emirp.Orientation.flip_last
#print axioms Emirp.Orientation.cell_unit
#print axioms Emirp.Orientation.decimal_totient

end Emirp.Orientation
