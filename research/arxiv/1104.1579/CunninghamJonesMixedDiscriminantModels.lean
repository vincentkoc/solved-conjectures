import Mathlib

/-! A simultaneous integral normalization for the quadratic and cubic discriminants at odd dyadic exponents. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset
open scoped Classical
noncomputable section

/-- Slots (2a) and (2a+1) select the quadratic and cubic at shift (a). -/
def weight (k : ℕ) := if k%2=0 then 1 else 2
def scale (H k : ℕ) := 4^(H-k/2)
def halfDegree (S : Finset ℕ) := ∑ k∈S,weight k
def baseAtom (R : Type*) [CommSemiring R] (H k : ℕ) : R[X] :=
  let s := scale H k
  if k%2=0 then X+C ((180*s : ℕ):R) else X^2+C ((352*s : ℕ):R)*X+C ((39168*s^2 : ℕ):R)
def normalAtom (R : Type*) [CommSemiring R] (H k : ℕ) := (baseAtom R H k).comp (X^2)
def bank (R : Type*) [CommSemiring R] (H : ℕ) (S : Finset ℕ) := ∏ k∈S,normalAtom R H k

theorem atom_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (H k : ℕ) :
    (normalAtom R H k).map f=normalAtom T H k := by
  by_cases e : k%2=0 <;> simp [normalAtom,baseAtom,e,_root_.map_ofNat]
theorem bank_map {R T : Type*} [CommSemiring R] [CommSemiring T] (f : R →+* T) (H : ℕ) (S : Finset ℕ) :
    (bank R H S).map f=bank T H S := by simp [bank,Polynomial.map_prod,atom_map]

theorem atom_shape (R : Type*) [CommSemiring R] [Nontrivial R] (H k : ℕ) :
    (normalAtom R H k).Monic ∧ (normalAtom R H k).natDegree=2*weight k := by
  dsimp [normalAtom,baseAtom,weight]
  split <;> simp only [add_comp,mul_comp,pow_comp,X_comp,C_comp]
  all_goals constructor <;> first | monicity <;> decide | compute_degree!

theorem bank_shape (R : Type*) [CommSemiring R] [Nontrivial R] [NoZeroDivisors R] (H : ℕ) (S : Finset ℕ) :
    (bank R H S).Monic ∧ (bank R H S).natDegree=2*halfDegree S := by
  constructor
  · exact monic_prod_of_monic _ _ (fun k _ => (atom_shape R H k).1)
  · unfold bank halfDegree
    rw [natDegree_prod _ _ (fun k _ => (atom_shape R H k).1.ne_zero),mul_sum]
    exact sum_congr rfl (fun k _ => (atom_shape R H k).2)

theorem half_bounds {S : Finset ℕ} (ne : S.Nonempty) : 0<halfDegree S ∧ halfDegree S≤2*S.card := by
  have pos (k : ℕ) : 0<weight k := by unfold weight;split <;> decide
  have le (k : ℕ) : weight k≤2 := by unfold weight;split <;> decide
  constructor
  · exact sum_pos (fun k _ => pos k) ne
  · have h := sum_le_sum (s:=S) (fun k _ => le k)
    simpa [halfDegree,mul_comm] using h

theorem bank_four (H : ℕ) (S : Finset ℕ) (k : ℕ) (low : k<2*halfDegree S) :
    4∣(bank ℤ H S).coeff k := by
  let f := Int.castRingHom (ZMod 4)
  have van (j : ℕ) : normalAtom (ZMod 4) H j=X^(2*weight j) := by
    unfold normalAtom baseAtom weight
    split <;> simp [Nat.cast_mul,Nat.cast_pow,show (180:ZMod 4)=0 by decide,
      show (352:ZMod 4)=0 by decide,show (39168:ZMod 4)=0 by decide,←pow_mul]
  have eq : (bank ℤ H S).map f=X^(2*halfDegree S) := by
    rw [bank_map]
    simp only [bank,van,Finset.prod_pow_eq_pow_sum,halfDegree,mul_sum]
  have h := congrArg (fun p : (ZMod 4)[X] => p.coeff k) eq
  rw [coeff_map,coeff_X_pow,if_neg (by omega)] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp h

#print axioms bank_shape
#print axioms bank_four
end
end CunninghamChain.JonesMixedShiftFields
