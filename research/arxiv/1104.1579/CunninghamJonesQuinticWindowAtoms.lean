import CunninghamJonesQuinticOddSquareClasses

/-! Homogenized integral quartics for the discriminants in a finite
shift window. The leading coefficient is one and all lower
coefficients are divisible by four. -/
namespace CunninghamChain.QuinticBanks
open Polynomial Finset JonesDiscriminantRank
open scoped Classical
noncomputable section

def scale (H k : ℕ) := 4^(H-k)
def atom (R : Type*) [CommSemiring R] (s : ℕ) : R[X] :=
  X^4+C ((119744*s:ℕ):R)*X^3+C ((6903600000*s^2:ℕ):R)*X^2+
    C ((184280000000000*s^3:ℕ):R)*X+C ((1938625000000000000*s^4:ℕ):R)
def bank (R : Type*) [CommSemiring R] (H : ℕ) (S : Finset ℕ) := ∏ k∈S,atom R (scale H k)
def argument (H t : ℕ) := 50000*4^H*2^t
def multiplier (s : ℕ) : ℤ := 45000000*(s:ℤ)^2

theorem atom_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (s : ℕ) :
    (atom R s).map f=atom T s := by simp [atom,_root_.map_ofNat]
theorem bank_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (H : ℕ) (S : Finset ℕ) :
    (bank R H S).map f=bank T H S := by simp [bank,Polynomial.map_prod,atom_map]
theorem atom_shape (R : Type*) [CommSemiring R] [Nontrivial R] (s : ℕ) :
    (atom R s).Monic ∧ (atom R s).natDegree=4 := by
  unfold atom
  constructor <;> first | monicity <;> decide | compute_degree!
theorem bank_shape (R : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] (H : ℕ) (S : Finset ℕ) :
    (bank R H S).Monic ∧ (bank R H S).natDegree=4*S.card := by
  refine ⟨monic_prod_of_monic _ _ (fun k _ => (atom_shape R _).1),?_⟩
  unfold bank
  rw [natDegree_prod _ _ (fun k _ => (atom_shape R _).1.ne_zero)]
  simp [(atom_shape R _).2,mul_comm]
theorem bank_four (H : ℕ) (S : Finset ℕ) (k : ℕ) (low : k<4*S.card) :
    4∣(bank ℤ H S).coeff k := by
  let f := Int.castRingHom (ZMod 4)
  have van (s : ℕ) : atom (ZMod 4) s=X^4 := by
    simp [atom,show (119744:ZMod 4)=0 by decide,show (6903600000:ZMod 4)=0 by decide,
      show (184280000000000:ZMod 4)=0 by decide,show (1938625000000000000:ZMod 4)=0 by decide]
  have eq : (bank ℤ H S).map f=X^(4*S.card) := by rw [bank_map];simp [bank,van,←pow_mul]
  have h := congrArg (fun p : (ZMod 4)[X] => p.coeff k) eq
  rw [coeff_map,coeff_X_pow,if_neg (by omega)] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h

theorem atom_specialization {t H k : ℕ} (odd : Odd t) (inside : k≤H) :
    (atom ℤ (scale H k)).eval (argument H t:ℤ)=5*actualDisc 5 t k*(multiplier (scale H k))^2 := by
  let c : ℤ := jonesConstant (t+2*k)
  have oc := odd.add_even (even_two.mul_right k)
  have rel : 3*c=2*((2:ℤ)^(t+2*k)+1) := by dsimp [c];exact_mod_cast JonesMonodromy.odd_constant_identity oc
  rw [pow_add,pow_mul,show (2:ℤ)^2=4 by decide] at rel
  have power : (4:ℤ)^H=4^(H-k)*4^k := by rw [←pow_add,Nat.sub_add_cancel inside]
  have tr : 81*delta c=3125*(3*c)^4-10032*(3*c)^3+19710*(3*c)^2-21600*(3*c)+10125 := by
    unfold delta;ring
  rw [rel] at tr
  rw [actual_delta]
  change (atom ℤ (scale H k)).eval (argument H t:ℤ)=5*delta c*(multiplier (scale H k))^2
  simp only [atom,eval_add,eval_mul,eval_pow,eval_X,eval_C,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    argument,scale,multiplier,power]
  linear_combination -(125000000000000*((4:ℤ)^(H-k))^4)*tr

#print axioms bank_four
#print axioms atom_specialization
end
end CunninghamChain.QuinticBanks
