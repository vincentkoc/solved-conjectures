import Erdos478WeightedCanonicalDeficit
import Erdos478GapVariance

/-! Reciprocal nearest-return gaps, restricted to prime lengths on the full factorial interval. -/
namespace Erdos478.ReturnSpectrum
open Finset GapVariance
noncomputable section

def reciprocalPrime (k : ℕ) : ℝ := if k.Prime then (k:ℝ)⁻¹ else 0

def removedMass (p : ℕ) (R : Finset ℕ) := ∑ k∈(range p \ R),reciprocalPrime k*coeff k p

theorem reciprocal_nonneg (k : ℕ) : 0≤reciprocalPrime k := by
  unfold reciprocalPrime
  split <;> positivity

theorem reciprocal_unit_cap {p : ℕ} (hp : p.Prime) (k : ℕ) : reciprocalPrime k*coeff k p≤1 := by
  by_cases hk : k.Prime
  · rw [reciprocalPrime,if_pos hk]
    have kk : (0:ℝ)<k := Nat.cast_pos.mpr hk.pos
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (coefficient_le (k:=k) hp)) (by positivity)).trans_eq (inv_mul_cancel₀ kk.ne')
  · simp [reciprocalPrime,hk]

theorem deletion_cost {p : ℕ} (hp : p.Prime) (R : Finset ℕ) :
    weightedDeficit reciprocalPrime p≤removedMass p R+R.card := by
  have hi := sum_inter_add_sum_sdiff (range p) R (fun k => reciprocalPrime k*coeff k p)
  have bound := sum_le_sum (s:=range p∩R) (fun k _ => reciprocal_unit_cap hp k)
  simp only [sum_const,nsmul_eq_mul,mul_one] at bound
  have size : ((range p∩R).card:ℝ)≤R.card := Nat.cast_le.mpr (card_le_card inter_subset_right)
  unfold weightedDeficit removedMass
  linarith only [hi,bound,size]

theorem prime_mass_bound (S : Finset Nat.Primes) :
    ∃ B : ℕ, ∀ p>B, p.Prime → ∑ i∈S,centered i p ≤ weightedDeficit reciprocalPrime p-mass S := by
  let bound (i : Nat.Primes) := max i.val (max ((i.val+2)^(i.val^2)) i.val.factorial)
  refine ⟨S.sup bound,?_⟩
  intro p above hp
  let T := S.map (Function.Embedding.subtype Nat.Prime)
  have lt (i : Nat.Primes) (hi : i∈S) : bound i<p := (le_sup hi).trans_lt above
  have sub : T⊆range p := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hk
    exact mem_range.mpr ((le_max_left ..).trans_lt (lt i hi))
  have eq (i : Nat.Primes) (hi : i∈S) :
      weight i*observation i p=reciprocalPrime i.val*coeff i.val p := by
    have r := coefficient_as_roots hp i.property.two_le ((le_max_right ..).trans_lt (lt i hi))
    rw [r,reciprocalPrime,if_pos i.property,weight,one_div]
    rfl
  have cmp : (∑ i∈S,weight i*observation i p)≤weightedDeficit reciprocalPrime p := by
    rw [sum_congr rfl eq]
    have same := sum_map S (Function.Embedding.subtype Nat.Prime) (fun k => reciprocalPrime k*coeff k p)
    apply le_trans same.symm.le
    exact sum_le_sum_of_subset_of_nonneg sub (fun k _ _ => mul_nonneg (reciprocal_nonneg k) (Nat.cast_nonneg _))
  simpa [centered,mul_sub,sum_sub_distrib,mass] using sub_le_sub_right cmp (mass S)

#print axioms reciprocalPrime
#print axioms removedMass
#print axioms reciprocal_nonneg
#print axioms reciprocal_unit_cap
#print axioms deletion_cost
#print axioms prime_mass_bound
end
end Erdos478.ReturnSpectrum
