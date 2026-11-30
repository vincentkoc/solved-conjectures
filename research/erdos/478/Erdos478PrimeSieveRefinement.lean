import Erdos478CoprimeUnitSlices
import Erdos478PrimeSieveCRT

/-! Refinement at one fresh prime, using its square as the new CRT coordinate. -/

namespace Erdos478.PrimeLengthSieve
open Finset
open scoped Classical
noncomputable section

def primeRefinement {M q : ℕ} [NeZero M] [Fact q.Prime] (cop : M.Coprime (q^2))
    (s : Finset (ZMod M)ˣ) : Finset (ZMod (M*q^2))ˣ :=
  (survivingRows s (fun u => digitPool q (classExponent u))).map (unitCRT cop).symm.toEquiv.toEmbedding

theorem mem_prime_refinement {M q : ℕ} [NeZero M] [Fact q.Prime] (cop : M.Coprime (q^2))
    (s : Finset (ZMod M)ˣ) {v : (ZMod (M*q^2))ˣ} :
    v∈primeRefinement cop s ↔ (unitCRT cop v).1∈s ∧
      (unitCRT cop v).2∉digitPool q (classExponent (unitCRT cop v).1) := by
  rw [primeRefinement,mem_map_equiv]
  change (unitCRT cop v)∈survivingRows s _ ↔ _
  simp only [survivingRows,mem_filter,mem_product,mem_univ,and_true]

theorem prime_refinement_contracts {M q : ℕ} [NeZero M] [Fact q.Prime] (large : 5≤q)
    (cop : M.Coprime (q^2)) (period : q-1∣M) (s : Finset (ZMod M)ˣ) :
    4*q*(primeRefinement cop s).card ≤ s.card*((4*q-1)*(q^2).totient) := by
  rw [primeRefinement,card_map,surviving_rows_card,mul_sum]
  calc
    _ ≤ ∑ _u∈s, (4*q-1)*(q^2).totient := by
      apply sum_le_sum
      intro u _
      exact prime_row_bound large (class_exponent_pos u)
        ((class_exponent_coprime u).coprime_dvd_right period).symm
    _ = _ := by simp

#print axioms primeRefinement
#print axioms mem_prime_refinement
#print axioms prime_refinement_contracts
end
end Erdos478.PrimeLengthSieve
