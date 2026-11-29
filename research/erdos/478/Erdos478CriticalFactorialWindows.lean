import Erdos478OrdinaryPrimeTolerance
import Erdos478CanonicalTwoEndpointWindows

/-! Canonical factorial residues and the worst actual deficit on critical-length windows. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology PrimeSpacing EndpointSpacing LocalSpacing
noncomputable section

def Accurate (p B : ℕ) (e : ℝ) :=
  ∀ a H : ℕ,0<a → a+H<p → H≤B →
    H*(1-e)≤(((Icc a (a+H)).image fun n => n.factorial%p).card:ℝ)

theorem excess_iff {p a H : ℕ} (hp : 0<H) {e : ℝ} (ep : 0≤e) :
    excess p a H≤e ↔ H*(1-e)≤((windowValues p a H).card:ℝ) := by
  let D := (windowValues p a H).card
  by_cases sub : D≤H
  · change ((H-D:ℕ):ℝ)/(H:ℝ)≤e ↔ _
    rw [div_le_iff₀ (Nat.cast_pos.mpr hp),Nat.cast_sub sub]
    change (H:ℝ)-D≤e*H ↔ H*(1-e)≤(D:ℝ)
    constructor <;> intro h <;> linarith only [h]
  · change ((H-D:ℕ):ℝ)/(H:ℝ)≤e ↔ H*(1-e)≤(D:ℝ)
    rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero,zero_div]
    have le : (H:ℝ)≤D := by exact_mod_cast (by omega : H≤D)
    exact iff_of_true ep (by linarith only [le,mul_nonneg (Nat.cast_nonneg H) ep])

theorem accurate_iff {p B : ℕ} {e : ℝ} (ep : 0≤e) : Accurate p B e ↔ maximalLoss p B≤e := by
  constructor
  · intro h
    exact maximal_le ep (fun H a hh hb ha endpt => (excess_iff hh ep).mpr (h a H ha endpt hb))
  · intro h a H ha endpt hb
    by_cases zero : H=0
    · simp [zero]
    exact (excess_iff (by omega) ep).mp ((excess_le_maximal (by omega) hb ha endpt).trans h)

theorem accurate_worst {p B H : ℕ} {e : ℝ} (ep : 0≤e) (h : Accurate p B e) (hb : H≤B) :
    worstRelativeLoss p H≤(1+H*e)/(H+1) := by
  let D (a : ℕ) := H+1-((Icc a (a+H)).image (fun n => n.factorial%p)).card
  let A := Ico 1 (p-H)
  have nonneg : 0≤1+(H:ℝ)*e := by positivity
  have point (a : ℕ) (ha : a∈A) : (D a:ℝ)≤1+H*e := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp ha
    have le := h a H lo (by omega) hb
    let S := ((Icc a (a+H)).image fun n => n.factorial%p).card
    have up : S≤H+1 := by apply card_image_le.trans;rw [Nat.card_Icc];omega
    have count : D a+S=H+1 := Nat.sub_add_cancel up
    have eq : (D a:ℝ)+S=H+1 := by exact_mod_cast count
    change (H:ℝ)*(1-e)≤(S:ℝ) at le
    linarith only [eq,le]
  change ((A.sup D:ℕ):ℝ)/((H:ℝ)+1)≤_
  apply div_le_div_of_nonneg_right _ (by positivity)
  have count : A.sup D≤⌊1+(H:ℝ)*e⌋₊ := Finset.sup_le fun a ha => Nat.le_floor (point a ha)
  exact (Nat.cast_le.mpr count).trans (Nat.floor_le nonneg)

#print axioms Accurate
#print axioms excess_iff
#print axioms accurate_iff
#print axioms accurate_worst
end
end Erdos478.MaximalWindows