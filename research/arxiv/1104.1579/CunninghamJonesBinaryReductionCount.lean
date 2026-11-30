import CunninghamJonesLocalDiscriminant
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization

/-! Binary reduction bounds the number of local Jones factors. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

abbrev Binary := (ZMod 2)[X]
def binaryCount (F : Binary) := (normalizedFactors F).card

theorem binaryCount_mul {A B : Binary} (ha : A≠0) (hb : B≠0) :
    binaryCount (A*B)=binaryCount A+binaryCount B := by
  simp [binaryCount,normalizedFactors_mul ha hb]

theorem binaryCount_prod {ι : Type*} (S : Finset ι) (f : ι→Binary) (nz : ∀ i∈S,f i≠0) :
    binaryCount (∏ i∈S,f i)=∑ i∈S,binaryCount (f i) := by
  induction S using Finset.induction_on with
  | empty => simp [binaryCount]
  | @insert i S fresh ih =>
    have rest (j : ι) (h : j∈S) := nz j (mem_insert_of_mem h)
    rw [prod_insert fresh,sum_insert fresh,binaryCount_mul (nz i (mem_insert_self ..)) (prod_ne_zero_iff.mpr rest),ih rest]

theorem binary_model (j : ℕ) : (integralModel j).map PadicInt.toZMod = X*(X^j-1) := by
  have two : (2:Binary)=0 := CharP.cast_eq_zero Binary 2
  have three : (3:Binary)=1 := by linear_combination two
  simp [integralModel,limitForm,pow_succ,two,three]
  ring

theorem binary_factor_bound {j : ℕ} (hj : 0<j) :
    (localFactors j).card≤binaryCount (X*(X^j-1)) := by
  let F (i : ↥(localFactors j)) := (integralFactor hj i).map PadicInt.toZMod
  have mon (i) : (F i).Monic := (factor_spec hj i).2.2.map _
  have size (i) : (F i).natDegree=i.val.natDegree :=
    ((factor_spec hj i).2.2.natDegree_map _).trans (factor_spec hj i).2.1
  have fee (i) : 1≤binaryCount (F i) := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro eq
    have no := Multiset.card_eq_zero.mp eq
    have unit := (normalizedFactors_eq_zero_iff (mon i).ne_zero).mp no
    have d := natDegree_eq_zero_of_isUnit unit
    rw [size i] at d
    exact (local_properties hj i.property).2.1.natDegree_pos.ne' d
  have sub := Polynomial.map_dvd PadicInt.toZMod (local_subproduct hj univ)
  rw [binary_model,Polynomial.map_prod] at sub
  have nz : (X*(X^j-1):Binary)≠0 := mul_ne_zero X_ne_zero (by simpa using X_pow_sub_C_ne_zero hj (1:ZMod 2))
  have all : (∏ i,F i)≠0 := prod_ne_zero_iff.mpr fun i _ => (mon i).ne_zero
  have cmp := Multiset.card_le_card ((dvd_iff_normalizedFactors_le_normalizedFactors all nz).mp sub)
  change binaryCount (∏ i,F i)≤_ at cmp
  rw [binaryCount_prod univ F (fun i _ => (mon i).ne_zero)] at cmp
  calc _ = ∑ _ : ↥(localFactors j),1 := by simp
       _ ≤ ∑ i,binaryCount (F i) := sum_le_sum fun i _ => fee i
       _ ≤ _ := cmp

#print axioms binary_factor_bound
end
end CunninghamChain.JonesFactorCounting
