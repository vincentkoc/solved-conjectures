import Erdos478SparseFactorialMultiplicityLaws

/-! The score for every cell uses only the labels at sampled indices.
The absent-residue cell gives a direct comparison with the pinned image fraction. -/
namespace Erdos478.MultiplicitySamples
open Filter Finset BinomialReadout ThinnedImages
open scoped Classical Topology
variable {α β : Type*} [DecidableEq β]

theorem estimate_local (J : Finset α) (f g : α → β) (same : ∀ i∈J,f i=g i) (r : ℝ) (k : ℕ) :
    estimate r k f J=estimate r k g J := by
  unfold BinomialReadout.estimate
  apply sum_congr (image_congr same)
  intro y _
  have eq : J.filter (fun i ↦ f i=y)=J.filter (fun i ↦ g i=y) := filter_congr fun i hi ↦ by rw [same i hi]
  rw [eq]

theorem cell_local (Y : Finset β) (J : Finset α) (f g : α → β) (same : ∀ i∈J,f i=g i)
    (s : ℝ) (k j M : ℕ) : sampledCell Y f s k j M J=sampledCell Y g s k j M J := by
  unfold sampledCell
  congr 1
  funext z
  exact congrArg (fun x : ℝ ↦ (Y.card:ℝ)-x) (estimate_local J f g same _ k)

noncomputable def guessed (s : ℕ → ℝ) (p : ℕ) (J : Finset ℕ) (j : ℕ) : ℝ :=
  let a := settings (selected s p)
  (if j≤a.1 then sampledCell (range p) (fun i : ℕ ↦ i.factorial%p) (s p) (degree p) j (depth a.2.1 j) J else 0)/p

theorem single_cell_loss (s : ℕ → ℝ) {p : ℕ} (hp : 0<p) (J : Finset ℕ) (j : ℕ) :
    |guessed s p J j-(factorialCells p j:ℝ)/p|≤calibratedLoss s p J := by
  let a := settings (selected s p)
  let V := window p
  let Y := range p
  let f := fun i : ℕ ↦ i.factorial%p
  let g := fun l ↦ sampledCell Y f (s p) (degree p) l (depth a.2.1 l) J
  change |(if j≤a.1 then g j else 0)/p-(multiplicity V Y f j:ℝ)/p|≤histogramLoss V Y f a.1 g/p
  rw [←sub_div,abs_div,abs_of_pos (by exact_mod_cast hp : 0<(p:ℝ))]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  unfold histogramLoss
  by_cases hi : j≤ max V.card a.1
  · exact single_le_sum (f:=fun i ↦ |(if i≤a.1 then g i else 0)-(multiplicity V Y f i:ℝ)|) (fun _ _ ↦ abs_nonneg _) (mem_range.mpr (Nat.lt_succ_of_le hi))
  · have ne : ∀ y∈Y,(V.filter (fun i ↦ f i=y)).card≠j := by
      intro y _ eq
      have le := card_filter_le V (fun i ↦ f i=y)
      omega
    have empty : Y.filter (fun y ↦ (V.filter (fun i ↦ f i=y)).card=j)=∅ := filter_eq_empty_iff.mpr ne
    rw [if_neg (show ¬j≤a.1 by omega),multiplicity,empty,card_empty,Nat.cast_zero,sub_zero,abs_zero]
    exact sum_nonneg fun _ _ ↦ abs_nonneg _

theorem missing_cell {p : ℕ} (hp : 0<p) : (factorialCells p 0:ℝ)/p=1-target p := by
  have h : (factorialCells p 0:ℝ)+(((Ico 1 p).image (fun i : ℕ ↦ i.factorial%p)).card:ℝ)=p := by exact_mod_cast zero_and_image hp
  have pp : (p:ℝ)≠0 := by exact_mod_cast hp.ne'
  unfold target window
  field_simp
  linarith

theorem guessed_absent_accurate {L : Filter ℕ} (base : L≤atTop) (s : ℕ → ℝ)
    (bounds : ∀ᶠ p in L,0≤ s p ∧ s p≤1/4) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p in L,probability s p (fun J ↦ ε≤|1-guessed s p J 0-target p|)<η := by
  filter_upwards [calibrated_histogram base s bounds signal ep et,bounds,(eventually_ge_atTop 1).filter_mono base] with p loss rng hp
  apply (chance_mono (window p) rng.1 (by linarith [rng.2] : s p≤1) ?_).trans_lt loss
  intro J _ h
  have eq : |1-guessed s p J 0-target p|=|guessed s p J 0-(factorialCells p 0:ℝ)/p| := by
    rw [missing_cell hp,abs_sub_comm]
    congr 1
    ring
  exact (eq ▸ h).trans (single_cell_loss s hp J 0)

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.estimate_local
#print axioms Erdos478.MultiplicitySamples.cell_local
#print axioms Erdos478.MultiplicitySamples.guessed
#print axioms Erdos478.MultiplicitySamples.single_cell_loss
#print axioms Erdos478.MultiplicitySamples.missing_cell
#print axioms Erdos478.MultiplicitySamples.guessed_absent_accurate
