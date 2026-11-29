import Erdos478TwoFifthsWindows
import Erdos478MovingEndpointWindows

/-! Worst-window loss using precisely the positive residue map from Erdős 478. -/
namespace Erdos478.EndpointSpacing
open Finset Filter Topology Real PrimeSpacing LocalSpacing WindowAverage
noncomputable section

/-- The maximum deficit over all valid starts, as a fraction of the H+1 positions. -/
def worstRelativeLoss (p H : ℕ) : ℝ :=
  (((Ico 1 (p-H)).sup (fun a => H+1-((Icc a (a+H)).image (fun n => n.factorial%p)).card):ℕ):ℝ)/(H+1)

theorem worst_loss_of_accurate {p H : ℕ} {u γ : ℝ} (h : AccurateWindows u γ p)
    (scale : (H:ℝ)≤(p:ℝ)^u) :
    worstRelativeLoss p H ≤ (1+H*(p:ℝ)^(-γ))/(H+1) := by
  let D (a : ℕ) := H+1-((Icc a (a+H)).image (fun n => n.factorial%p)).card
  let A := Ico 1 (p-H)
  have nonneg : 0≤1+(H:ℝ)*(p:ℝ)^(-γ) := by positivity
  have b (a : ℕ) (ha : a∈A) : (D a:ℝ)≤1+H*(p:ℝ)^(-γ) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp ha
    have e := h a H lo (by omega) scale
    have upper : (windowValues p a H).card≤H+1 := by apply card_image_le.trans;rw [Nat.card_Icc];omega
    have eq : D a+(windowValues p a H).card=H+1 := Nat.sub_add_cancel upper
    have eq' : (D a:ℝ)+((windowValues p a H).card:ℝ)=(H:ℝ)+1 := by exact_mod_cast eq
    linarith only [e,eq']
  change ((A.sup D:ℕ):ℝ)/((H:ℝ)+1)≤_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have bound : A.sup D≤⌊1+(H:ℝ)*(p:ℝ)^(-γ)⌋₊ := Finset.sup_le (fun a ha => Nat.le_floor (b a ha))
  exact (Nat.cast_le.mpr bound).trans (Nat.floor_le nonneg)

theorem worst_two_fifths {u γ : ℝ} (pos : 0<γ) (first : γ<1/5) (second : u+γ<2/5) :
    Tendsto (fun X => primeFraction X (fun p => ∀ H : ℕ, (H:ℝ)≤(p:ℝ)^u →
      worstRelativeLoss p H ≤ (1+H*(p:ℝ)^(-γ))/(H+1))) atTop (𝓝 1) := by
  apply eventual_prime_fraction (two_fifths_windows pos first second)
  exact Eventually.of_forall fun _ _ a _ size => worst_loss_of_accurate a size

theorem three_eighths_windows :
    Tendsto (fun X => primeFraction X (fun p => ∀ H : ℕ, (H:ℝ)≤(p:ℝ)^(3/8:ℝ) →
      worstRelativeLoss p H ≤ (1+H*(p:ℝ)^(-(1/50:ℝ)))/(H+1))) atTop (𝓝 1) := by
  exact worst_two_fifths (by norm_num) (by norm_num) (by norm_num)

theorem gap_two_loss : worstRelativeLoss 11 2=1/3 := by
  have e : (Ico 1 (11-2)).sup (fun a => 2+1-((Icc a (a+2)).image (fun n => n.factorial%11)).card)=1 := by decide
  rw [worstRelativeLoss,e]
  norm_num

#print axioms worstRelativeLoss
#print axioms worst_loss_of_accurate
#print axioms worst_two_fifths
#print axioms three_eighths_windows
#print axioms gap_two_loss
end
end Erdos478.EndpointSpacing
