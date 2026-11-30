import AlmostPerfectCarrierSplit
import QuasiperfectAggregateCount

/-! # Counting the quadratic cofactors over the supported square roots -/

open Finset Nat
open scoped ArithmeticFunction.sigma
namespace AlmostPerfectNumbers.NegativeShift

def cofactors (M r k e : ℕ) : Finset ℕ :=
  let m := σ 1 (r*e^2)
  if Odd m then (range (M/e+1)).filter (fun f : ℕ ↦ ((k*(r*e^2):ℕ):ZMod m)*(f:ZMod m)^2=1)
  else ∅

def values (M r k : ℕ) (E : Finset ℕ) := E.biUnion (fun e ↦
  (cofactors M r k e).image (fun f ↦ r*(e*f)^2))

theorem cofactor_weight (M r k e : ℕ) (rp : 0<r) (ep : 0<e) :
    ((cofactors M r k e).card:ℝ) ≤ ((M:ℝ)/e^3+1)*(σ 1 (r*e^2)).divisors.card := by
  let m := σ 1 (r*e^2)
  have lower : e^2 ≤ m := by
    have h := Nat.le_mul_of_pos_left (e^2) rp
    dsimp [m]
    rw [ArithmeticFunction.sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  by_cases ho : Odd m
  · have hc := cofactor_interval m (k*(r*e^2)) (M/e) ho
    have b : ((cofactors M r k e).card:ℝ) ≤ (((M/e/m:ℕ):ℝ)+1)*m.divisors.card := by
      simp only [cofactors,show Odd (σ 1 (r*e^2)) from ho,if_true]
      exact_mod_cast hc
    have ee : (0:ℝ)<e := by exact_mod_cast ep
    apply b.trans
    gcongr
    calc
      ((M/e/m:ℕ):ℝ) ≤ ((M/e:ℕ):ℝ)/m := Nat.cast_div_le
      _ ≤ ((M:ℝ)/e)/e^2 := div_le_div₀ (by positivity) Nat.cast_div_le
        (by positivity) (by exact_mod_cast lower)
      _ = _ := by ring
  · simp only [cofactors,if_neg (show ¬Odd (σ 1 (r*e^2)) from ho),card_empty,Nat.cast_zero]
    positivity

theorem values_count {M D H T r k : ℕ} (E : Finset ℕ) (rp : 0<r) (dp : 0<D)
    (window : E ⊆ Icc D H) (budget : ∀ e ∈ E, (σ 1 (r*e^2)).divisors.card ≤ T) :
    ((values M r k E).card:ℝ) ≤ T*((M:ℝ)*(2/(D:ℝ)^2)+E.card) := by
  have count : (values M r k E).card ≤ ∑ e ∈ E, (cofactors M r k e).card :=
    Finset.card_biUnion_le.trans (sum_le_sum (fun _ _ ↦ card_image_le))
  have tail : ∑ e ∈ E, 1/(e:ℝ)^3 ≤ 2/(D:ℝ)^2 :=
    (sum_le_sum_of_subset_of_nonneg window (fun _ _ _ ↦ by positivity)).trans
      (QuasiperfectNumbers.DivisorSpacing.inverse_cube_tail dp)
  calc
    _ ≤ ∑ e ∈ E, ((cofactors M r k e).card:ℝ) := by exact_mod_cast count
    _ ≤ ∑ e ∈ E, (((M:ℝ)/e^3+1)*T) := by
      apply sum_le_sum
      intro e he
      apply (cofactor_weight M r k e rp (dp.trans_le (mem_Icc.mp (window he)).1)).trans
      gcongr
      exact_mod_cast budget e he
    _ = (T:ℝ)*((M:ℝ)*(∑ e ∈ E, 1/(e:ℝ)^3)+E.card) := by
      simp_rw [div_eq_mul_inv]
      rw [←Finset.sum_mul, Finset.sum_add_distrib,←Finset.mul_sum]
      simp;ring
    _ ≤ _ := by gcongr

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.cofactor_weight
#print axioms AlmostPerfectNumbers.NegativeShift.values_count
