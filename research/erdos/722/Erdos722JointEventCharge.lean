import Erdos722FreeLayerRates
import Erdos722AmbientFreeTraceCost
import Erdos722SharedFreePairBudget

/-! Bound the simultaneous union of matches using a single pair partition. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

private theorem charge_free_pairs {n : ℕ} (large : 23≤n) (a b f s : ℝ)
    (ha : 0≤a) (hb : 0≤b) (hf : 0≤f) (hs : 0≤s)
    (budget : 6*a+12*b+20*f≤(n:ℝ)^2) (singletons : 4*s≤n*b) :
    ((n/2:ℕ):ℝ)*(f^2*binomialMatchCost n 5+s*binomialMatchCost n 4)+
      a*((n:ℝ)/(3*n.choose 3))+b*((n:ℝ)/(4*n.choose 4))+f*((n:ℝ)/(5*n.choose 5))≤19/20 := by
  have half : ((n/2:ℕ):ℝ)≤n/2 := by
    have h : 2*((n/2:ℕ):ℝ)≤n := by exact_mod_cast (show 2*(n/2)≤n by omega)
    linarith
  have square : f^2≤(n:ℝ)^2/20*f := by
    rw [pow_two f]
    exact mul_le_mul_of_nonneg_right (by linarith) hf
  have singleton : s≤(n:ℝ)*b/4 := by linarith
  have p4 : 0≤binomialMatchCost n 4 := by unfold binomialMatchCost;positivity
  have p5 : 0≤binomialMatchCost n 5 := by unfold binomialMatchCost;positivity
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  let S := ((n/2:ℕ):ℝ)*(f^2*binomialMatchCost n 5+s*binomialMatchCost n 4)+
    a*((n:ℝ)/(3*n.choose 3))+b*((n:ℝ)/(4*n.choose 4))+f*((n:ℝ)/(5*n.choose 5))
  have bound : S≤(n:ℝ)/2*((n^2/20*f)*binomialMatchCost n 5+(n*b/4)*binomialMatchCost n 4)+
      a*((n:ℝ)/(3*n.choose 3))+b*((n:ℝ)/(4*n.choose 4))+f*((n:ℝ)/(5*n.choose 5)) := by
    dsimp only [S]
    gcongr
  obtain ⟨t,q,k⟩ := free_layer_rates_at_twenty_three large
  have lhs : (n:ℝ)^2*S≤(n:ℝ)^2*(19/20) := calc
    _ ≤ _ := mul_le_mul_of_nonneg_left bound (sq_nonneg _)
    _ = 6*a*tripleRate n+12*b*quadrupleRate n+20*f*quintupleRate n := by
      simp only [tripleRate,quadrupleRate,quintupleRate,binomialMatchCost,div_eq_mul_inv,mul_inv_rev]
      ring
    _ ≤ (6*a+12*b+20*f)*(19/20) := by
      rw [add_mul,add_mul]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right budget (by norm_num)
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos npos)).mp lhs

theorem noninvolutive_event_charge {v : ℕ} {D : Finset (Finset (Fin v))}
    (des : D.IsBlockDesign 2 5) (U : Finset (Fin v)) (large : 23≤v-U.card) :
    let n := v-U.card
    let c := fun (q : ℕ) => ((freeSizeLayer D U q).card:ℝ)*((n:ℝ)/((q:ℝ)*n.choose q))
    ((n/2:ℕ):ℝ)*binomialTraceCost D U 2 5+c 3+c 4+c 5≤19/20 := by
  let n := v-U.card
  have lim : n.choose 2*2≤n^2 := by
    rw [Nat.choose_two_right,pow_two]
    exact (Nat.div_mul_le_self ..).trans (Nat.mul_le_mul_left _ (Nat.sub_le ..))
  have load := (Nat.mul_le_mul_right 2 (free_layers_joint_load des U)).trans lim
  have natBudget : 6*(freeSizeLayer D U 3).card+12*(freeSizeLayer D U 4).card+
      20*(freeSizeLayer D U 5).card≤n^2 := by omega
  have zero := trace_layer_card (r:=0) des U (by decide)
  simp only [powersetCard_zero,sum_singleton,Nat.sub_zero] at zero
  dsimp only
  rw [rank_two_trace_cost,zero]
  let f (q : ℕ) := ((freeSizeLayer D U q).card:ℝ)
  let s := ((∑ R∈U.powersetCard 1,(traceFibre D U R).card^2:ℕ):ℝ)
  have joint : 6*f 3+12*f 4+20*f 5≤(n:ℝ)^2 := by
    dsimp only [f]
    exact_mod_cast natBudget
  have singles : 4*s≤(n:ℝ)*f 4 := by
    dsimp only [s,f,n]
    exact_mod_cast singleton_trace_square_load des U
  have non (q : ℕ) : 0≤f q := Nat.cast_nonneg _
  have result := charge_free_pairs (n:=n) large (f 3) (f 4) (f 5) s (non _) (non _) (non _)
    (Nat.cast_nonneg _) joint singles
  simpa only [Nat.cast_ofNat] using result

#print axioms noninvolutive_event_charge
end
end Erdos722.CyclicPacking
