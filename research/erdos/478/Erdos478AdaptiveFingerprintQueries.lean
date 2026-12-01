import Erdos478LocalHistogramObservations

/-! The same readout answers every multiplicity query, including queries
chosen after inspecting the sample. Each query counts residue classes. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Classical Topology

noncomputable def queryCounts (p : ℕ) (B : Finset ℕ) : ℝ :=
  ((range p).filter (fun y ↦ ((window p).filter (fun i ↦ i.factorial%p=y)).card∈B)).card/(p:ℝ)

theorem query_group (p : ℕ) (B : Finset ℕ) :
    queryCounts p B=∑ j∈B,(factorialCells p j:ℝ)/p := by
  rw [←sum_div]
  unfold queryCounts
  congr 1
  have h := group_cells (window p) (range p) (fun i : ℕ ↦ i.factorial%p) B (fun _ ↦ (1:ℝ))
  simpa only [one_mul,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,mul_one,factorialCells] using h.symm

theorem adaptive_event_loss (s : ℕ → ℝ) {p : ℕ} (hp : 0<p) (J : Finset ℕ) (B : Finset ℕ) :
    |(∑ j∈B,guessed s p J j)-queryCounts p B|≤calibratedLoss s p J := by
  rw [query_group,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  let a := settings (selected s p)
  let V := window p
  let Y := range p
  let f := fun i : ℕ ↦ i.factorial%p
  let g := fun l ↦ sampledCell Y f (s p) (degree p) l (depth a.2.1 l) J
  let T := range (max V.card a.1+1)
  let e (j : ℕ) := |(if j≤a.1 then g j else 0)-(multiplicity V Y f j:ℝ)|
  have zero {j : ℕ} (out : j∉T) : e j=0 := by
    have high : max V.card a.1<j := by simpa only [T,mem_range,not_lt,Nat.succ_le_iff] using out
    have empty : Y.filter (fun y ↦ (V.filter (fun i ↦ f i=y)).card=j)=∅ := filter_eq_empty_iff.mpr fun y _ eq ↦
      (not_le_of_gt ((le_max_left V.card a.1).trans_lt high)) (eq ▸ card_filter_le V _)
    simp only [e,if_neg (show ¬j≤a.1 by omega),multiplicity,empty,card_empty,Nat.cast_zero,sub_zero,abs_zero]
  have inside : (∑ j∈B,e j)=∑ j∈B∩T,e j := (sum_subset inter_subset_left (fun j hj absent ↦ zero (fun ht ↦ absent (mem_inter.mpr ⟨hj,ht⟩)))).symm
  have norm (j : ℕ) : |guessed s p J j-(factorialCells p j:ℝ)/p|=e j/p := by
    change |(if j≤a.1 then g j else 0)/(p:ℝ)-(multiplicity V Y f j:ℝ)/(p:ℝ)|=_
    rw [←sub_div,abs_div,abs_of_pos (by exact_mod_cast hp : 0<(p:ℝ))]
  rw [sum_congr rfl (fun j _ ↦ norm j),←sum_div,inside]
  exact div_le_div_of_nonneg_right (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun i _ _ ↦ abs_nonneg _)) (Nat.cast_nonneg _)

theorem universal_histogram_queries {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤ s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p in L,
      probability s p (fun J ↦ ∃ B : Finset ℕ,ε≤|(∑ j∈B,guessed s p J j)-queryCounts p B|)<η := by
  filter_upwards [calibrated_histogram base s bounds signal ep et,bounds,(eventually_ge_atTop 1).filter_mono base] with p loss rng hp
  apply (chance_mono (window p) rng.1 (by linarith [rng.2] : s p≤1) ?_).trans_lt loss
  rintro J _ ⟨B,err⟩
  exact err.trans (adaptive_event_loss s hp J B)

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.queryCounts
#print axioms Erdos478.MultiplicitySamples.query_group
#print axioms Erdos478.MultiplicitySamples.adaptive_event_loss
#print axioms Erdos478.MultiplicitySamples.universal_histogram_queries
