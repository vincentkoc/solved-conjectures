import CunninghamJonesConsecutiveConstants
import HosoyaLucasShiftIdentities

/-! Lucas-number restrictions on reducible Jones polynomials of fixed degree. -/
namespace CunninghamChain.JonesLucasCoefficients
open Polynomial JonesRoughDegrees
open Arxiv.«2211.10788».ProgressionClosure (lucas lucas_cast)
noncomputable section

theorem lucas_step (n : ℕ) : lucas (n+2)=lucas n+lucas (n+1) := by
  apply Nat.cast_injective (R:=ℤ)
  simp only [Nat.cast_add,lucas_cast]
  rw [Nat.fib_add_two (n:=n+1),Nat.fib_add_two (n:=n)]
  push_cast
  ring

/-- Power sums of the two roots of X²−X−1 compute the Lucas numbers over
any commutative ring, including rings of composite characteristic. -/
theorem power_sum {R : Type*} [CommRing R] {a b : R} (hs : a+b=1) (hp : a*b= -1) (n : ℕ) :
    a^n+b^n=(lucas n:R) := by
  have ha : a^2=a+1 := by linear_combination a*hs-hp
  have hb : b^2=b+1 := by linear_combination b*hs-hp
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simpa [lucas] using hs
  | more n prev next =>
    rw [lucas_step,Nat.cast_add,←prev,←next,pow_add,pow_add,ha,hb,pow_succ,pow_succ]
    ring

/-- For consecutive factor constants the two resultant congruences over
the coefficient minus one force a single integer Lucas congruence. -/
theorem lucas_congruence {m u n : ℕ} (hm : 2 ≤ m) (prod : u*(u+1)=m)
    (hu : (u:ZMod (m-1))^n=1) (hv : ((u+1:ℕ):ZMod (m-1))^n=1) :
    (lucas n : ZMod (m-1))=1+(-1)^n := by
  have red : (m:ZMod (m-1))=1 := by
    calc
      _ = ((m-1+1:ℕ):ZMod (m-1)) := congrArg (Nat.cast (R:=ZMod (m-1))) (by omega)
      _ = 1 := by push_cast; simp
  have mul : (u:ZMod (m-1))*((u+1:ℕ):ZMod (m-1))=1 := by rw [←Nat.cast_mul,prod,red]
  have e := power_sum (a:=((u+1:ℕ):ZMod (m-1))) (b:= -(u:ZMod (m-1)))
    (by push_cast; ring) (by linear_combination -mul) n
  rw [←e,hv,neg_eq_neg_one_mul (u:ZMod (m-1)),mul_pow,hu,mul_one]

theorem lucas_ge_three (k : ℕ) : 3 ≤ lucas (k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [lucas_step (k+1)]
    exact ih.trans (Nat.le_add_left _ _)

/-- With the degree coprime to φ(m), every reducible coefficient minus one
divides the single integer L_{j+1}−2. The coefficient has no smoothness bound. -/
theorem coefficient_dvd_lucas {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (cop : j.Coprime m.totient)
    (red : ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ))) :
    m-1 ∣ lucas (j+1)-2 := by
  obtain ⟨u,_,prod,hu,hv⟩ := consecutive_powers_of_reducible hm hj cop red
  have odd : Odd j := (cop.coprime_dvd_right ((even_iff_two_dvd).mp (Nat.totient_even hm))).odd_of_right
  have ev : Even (j+1) := by obtain ⟨k,hk⟩ := odd; exact ⟨k+1,by omega⟩
  have cong := lucas_congruence (by omega : 2 ≤ m) prod.symm hu hv
  have lb := lucas_ge_three (j-1)
  rw [show j-1+2=j+1 by omega] at lb
  rw [ev.neg_one_pow] at cong
  apply (ZMod.natCast_eq_zero_iff ..).mp
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat]
  linear_combination cong

/-- An explicit coefficient cutoff for every fixed positive degree. -/
theorem irreducible_above_lucas {m j : ℕ} (hm : 3 ≤ m) (hj : 0<j) (cop : j.Coprime m.totient)
    (large : lucas (j+1) ≤ m) :
    Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) := by
  by_contra red
  have lb := lucas_ge_three (j-1)
  rw [show j-1+2=j+1 by omega] at lb
  have := Nat.le_of_dvd (by omega : 0 < lucas (j+1)-2) (coefficient_dvd_lucas hm hj cop red)
  omega

#print axioms coefficient_dvd_lucas
#print axioms irreducible_above_lucas
#print axioms power_sum
#print axioms lucas_congruence
end
end CunninghamChain.JonesLucasCoefficients
