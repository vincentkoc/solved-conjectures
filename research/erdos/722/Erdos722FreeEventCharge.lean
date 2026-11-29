import Erdos722AmbientFreeTraceCost

/-! The same free-order budget pays for all distinct matches and both
possible periodic sizes. The count is independent of the ambient order. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

private theorem combine_free_counts (n b s a f : ℕ)
    (hb : 20*b≤n^2) (hs : 48*s≤n^3) (ha : 6*a≤n^2) (hf : 20*f≤n^2) :
    ((n/2:ℕ):ℝ)*((b:ℝ)^2*binomialMatchCost n 5+(s:ℝ)*binomialMatchCost n 4)+
      (a:ℝ)*((n:ℝ)/(3*n.choose 3))+(f:ℝ)*((n:ℝ)/(5*n.choose 5)) ≤ fiveFreeBudget n := by
  have halfN : 2*(n/2)≤n := by omega
  have half : ((n/2:ℕ):ℝ)≤(n:ℝ)/2 := by
    have h : 2*((n/2:ℕ):ℝ)≤n := by exact_mod_cast halfN
    linarith only [h]
  have bR : (b:ℝ)≤(n:ℝ)^2/20 := by
    have h : 20*(b:ℝ)≤(n:ℝ)^2 := by exact_mod_cast hb
    linarith only [h]
  have sR : (s:ℝ)≤(n:ℝ)^3/48 := by
    have h : 48*(s:ℝ)≤(n:ℝ)^3 := by exact_mod_cast hs
    linarith only [h]
  have aR : (a:ℝ)≤(n:ℝ)^2/6 := by
    have h : 6*(a:ℝ)≤(n:ℝ)^2 := by exact_mod_cast ha
    linarith only [h]
  have fR : (f:ℝ)≤(n:ℝ)^2/20 := by
    have h : 20*(f:ℝ)≤(n:ℝ)^2 := by exact_mod_cast hf
    linarith only [h]
  have c4 : 0≤binomialMatchCost n 4 := by unfold binomialMatchCost;positivity
  have c5 : 0≤binomialMatchCost n 5 := by unfold binomialMatchCost;positivity
  calc
    _ ≤ (n:ℝ)/2*(((n:ℝ)^2/20)^2*binomialMatchCost n 5+((n:ℝ)^3/48)*binomialMatchCost n 4)+
        ((n:ℝ)^2/6)*((n:ℝ)/(3*n.choose 3))+((n:ℝ)^2/20)*((n:ℝ)/(5*n.choose 5)) := by
          gcongr
    _ = _ := by
      simp only [fiveFreeBudget,binomialMatchCost,div_eq_mul_inv,mul_inv_rev]
      ring

theorem total_free_event_charge {v : ℕ} {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) :
    let N := v-U.card
    ((N/2:ℕ):ℝ)*binomialTraceCost D U 2 5+
      ((freeSizeLayer D U 3).card:ℝ)*((N:ℝ)/(3*N.choose 3))+
      ((freeSizeLayer D U 5).card:ℝ)*((N:ℝ)/(5*N.choose 5)) ≤ fiveFreeBudget N := by
  have a := free_layer_power_bound des U 3
  have f := free_layer_power_bound des U 5
  norm_num [Nat.choose_eq_descFactorial_div_factorial,Nat.descFactorial,Nat.factorial] at a f
  obtain ⟨b,s⟩ := free_trace_power_bounds des U
  dsimp only
  rw [rank_two_trace_cost]
  exact combine_free_counts _ _ _ _ _ b s a f

#print axioms total_free_event_charge
end
end Erdos722.CyclicPacking
