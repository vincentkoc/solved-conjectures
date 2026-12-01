import CunninghamJonesBoundedSquareValues

/-! Monic integral factors for the cubic resolvent discriminants at dyadic quartic shifts. -/
namespace CunninghamChain.JonesQuarticBanks
open Polynomial Finset
open scoped Classical
noncomputable section

def shiftScale (H k : ℕ) := 4^(H-k)
def baseAtom (R : Type*) [CommSemiring R] (s : ℕ) : R[X] :=
  X^3 + C ((3708*s : ℕ):R)*X^2 + C ((1428*4096*s^2 : ℕ):R)*X + C ((191*4096^2*s^3 : ℕ):R)
def atom (R : Type*) [CommSemiring R] (H k : ℕ) := (baseAtom R (shiftScale H k)).comp (X^2)
def bank (R : Type*) [CommSemiring R] (H : ℕ) (S : Finset ℕ) := ∏ k∈S,atom R H k

theorem base_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (s : ℕ) :
    (baseAtom R s).map f=baseAtom T s := by simp [baseAtom,_root_.map_ofNat]
theorem atom_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (H k : ℕ) :
    (atom R H k).map f=atom T H k := by simp [atom,Polynomial.map_comp,base_map]
theorem bank_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (H : ℕ) (S : Finset ℕ) :
    (bank R H S).map f=bank T H S := by simp [bank,Polynomial.map_prod,atom_map]

theorem base_shape (R : Type*) [CommSemiring R] [Nontrivial R] (s : ℕ) :
    (baseAtom R s).Monic ∧ (baseAtom R s).natDegree=3 := by
  unfold baseAtom
  constructor <;> first | monicity <;> decide | compute_degree!

theorem atom_shape (R : Type*) [CommSemiring R] [Nontrivial R] (H k : ℕ) :
    (atom R H k).Monic ∧ (atom R H k).natDegree=6 := by
  dsimp [atom,baseAtom]
  simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp]
  constructor <;> first | monicity <;> decide | compute_degree!

theorem bank_shape (R : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] (H : ℕ) (S : Finset ℕ) :
    (bank R H S).Monic ∧ (bank R H S).natDegree=6*S.card := by
  refine ⟨monic_prod_of_monic _ _ (fun k _ => (atom_shape R H k).1),?_⟩
  unfold bank
  rw [natDegree_prod _ _ (fun k _ => (atom_shape R H k).1.ne_zero)]
  simp [(atom_shape R H _).2,mul_comm]

theorem bank_four (H : ℕ) (S : Finset ℕ) (k : ℕ) (low : k<6*S.card) :
    4∣(bank ℤ H S).coeff k := by
  let f := Int.castRingHom (ZMod 4)
  have van (j : ℕ) : atom (ZMod 4) H j=X^6 := by
    simp [atom,baseAtom,show (3708:ZMod 4)=0 by decide,show (5849088:ZMod 4)=0 by decide,show (3204448256:ZMod 4)=0 by decide,←pow_mul]
  have eq : (bank ℤ H S).map f=X^(6*S.card) := by
    rw [bank_map];simp [bank,van,←pow_mul]
  have h := congrArg (fun p : (ZMod 4)[X] => p.coeff k) eq
  rw [coeff_map,coeff_X_pow,if_neg (by omega)] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h

#print axioms bank_shape
#print axioms bank_four
end
end CunninghamChain.JonesQuarticBanks
