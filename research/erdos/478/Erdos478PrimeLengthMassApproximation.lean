import Erdos478PrimeSieveAdmissibility
import Erdos478PrimeBandWeights

/-! Transfer finite inner approximations to the inclusive Mangoldt mass
using only the prime number theorem for each fixed reduced class union. -/

namespace Erdos478.PrimeLengthSieve
open Finset Filter BandWeights ArithmeticFunction
open scoped Topology Classical
noncomputable section

def fixedClassMass := ∀ {q : ℕ} [NeZero q] (s : Finset ℕ),
  (∀ r∈s,r<q ∧ r.Coprime q) → countingInput (fun n => n%q∈s) (s.card*(1/(q.totient:ℝ)))

theorem total_mass_of_classes (h : fixedClassMass) : countingInput (fun _ => True) 1 := by
  have all := h (q:=1) {0} (by simp)
  simpa only [Nat.mod_one,mem_singleton,eq_self,card_singleton,Nat.cast_one,
    Nat.totient_one,div_one,one_mul] using all

theorem mass_monotone {P Q : ℕ → Prop} (sub : ∀ n, P n → Q n) (N : ℕ) : mass P N≤mass Q N := by
  unfold mass
  apply sum_le_sum
  intro n _
  by_cases p : P n
  · simp [p,sub n p]
  · by_cases q : Q n <;> simp [p,q,vonMangoldt_nonneg]

theorem certified_mass_of_classes (h : fixedClassMass) : countingInput digitCertified 1 := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨M,nz,s,valid,inside,large⟩ := finite_digit_certificates (sub_pos.mpr hb)
    have gap : b<s.card*(1/(M.totient:ℝ)) := by linarith
    filter_upwards [(h s valid).eventually_const_lt gap] with N low
    exact low.trans_le (div_le_div_of_nonneg_right (mass_monotone inside N) (Nat.cast_nonneg _))
  · intro b hb
    filter_upwards [(total_mass_of_classes h).eventually_lt_const hb] with N upper
    exact (div_le_div_of_nonneg_right (mass_monotone (Q:=fun _ => True) (fun _ _ => trivial) N)
      (Nat.cast_nonneg _)).trans_lt upper

#print axioms fixedClassMass
#print axioms total_mass_of_classes
#print axioms mass_monotone
#print axioms certified_mass_of_classes
end
end Erdos478.PrimeLengthSieve
