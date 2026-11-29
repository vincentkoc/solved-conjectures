import Erdos722FreeTraceLayers
import Erdos722BinomialTraceAvoidance
import Erdos722FreeCycleBudget

/-! The empty trace and the sum of squared singleton trace sizes have
bounds in the free order alone, uniformly in the prescribed fixed set. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

theorem free_layer_power_bound {v k : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 k)
    (U : Finset (Fin v)) (j : ℕ) :
    2*j.choose 2*(freeSizeLayer D U j).card ≤ (v-U.card)^2 := by
  let n := v-U.card
  have doubled := Nat.mul_le_mul_right 2 (free_layer_pair_load des U j)
  have lim : n.choose 2*2 ≤ n^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  change _ ≤ n^2
  simpa only [n,mul_assoc,mul_left_comm,mul_comm] using doubled.trans lim

theorem free_trace_power_bounds {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) :
    20*(traceFibre D U ∅).card ≤ (v-U.card)^2 ∧
    48*∑ R∈U.powersetCard 1,(traceFibre D U R).card^2 ≤ (v-U.card)^3 := by
  have h5 := free_layer_power_bound des U 5
  have zero := trace_layer_card (r:=0) des U (by decide)
  simp only [powersetCard_zero,sum_singleton,Nat.sub_zero] at zero
  rw [←zero] at h5
  have h4 := free_layer_power_bound des U 4
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at h4 h5
  refine ⟨h5,?_⟩
  have first := Nat.mul_le_mul_right 12 (singleton_trace_square_load des U)
  have second := Nat.mul_le_mul_left (v-U.card) h4
  nlinarith only [first,second]

theorem rank_two_trace_cost {v : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v)) :
    binomialTraceCost D U 2 5 = ((traceFibre D U ∅).card:ℝ)^2*binomialMatchCost (v-U.card) 5+
      ((∑ R∈U.powersetCard 1,(traceFibre D U R).card^2:ℕ):ℝ)*binomialMatchCost (v-U.card) 4 := by
  classical
  unfold binomialTraceCost
  rw [Fintype.sum_sigma,Fin.sum_univ_two]
  have layer (r j : ℕ) :
      (∑ R : U.powersetCard r,((traceFibre D U R.val).card:ℝ)^2*binomialMatchCost (v-U.card) j) =
      ∑ R∈U.powersetCard r,((traceFibre D U R).card:ℝ)^2*binomialMatchCost (v-U.card) j :=
    (U.powersetCard r).sum_coe_sort (fun R => ((traceFibre D U R).card:ℝ)^2*binomialMatchCost (v-U.card) j)
  simp only [Fin.val_zero,Fin.val_one,Nat.sub_zero,show 5-1=4 by decide]
  rw [layer 0 5,layer 1 4,powersetCard_zero,sum_singleton]
  simp only [Nat.cast_sum,Nat.cast_pow,Finset.sum_mul]

#print axioms free_layer_power_bound
#print axioms free_trace_power_bounds
#print axioms rank_two_trace_cost
end
end Erdos722.CyclicPacking
