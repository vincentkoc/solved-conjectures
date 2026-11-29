import Erdos478AnchoredPairInjection
import Erdos478MaximalWindowExcess

/-! The largest collision count per step over all positive windows admitting a short rational lift. -/
namespace Erdos478.AnchoredMass
open Finset WindowAverage MaximalWindows
open scoped Classical
noncomputable section

private def scores (p T Q : ℕ) : Finset ℝ := insert 0 <|
  ((windows p T).filter fun z => HasAnchor p z.2 z.1 T Q).image fun z => (pairEnergy p z.2 z.1:ℝ)/z.1

def worstEnergy (p T Q : ℕ) : ℝ := (scores p T Q).max' (insert_nonempty ..)

theorem worst_nonneg (p T Q : ℕ) : 0≤worstEnergy p T Q := le_max' _ 0 (mem_insert_self ..)

theorem ratio_le_worst {p a H T Q : ℕ} (ha : 0<a) (ep : a+H<p) (lift : HasAnchor p a H T Q) :
    (pairEnergy p a H:ℝ)/H≤worstEnergy p T Q := by
  by_cases zero : H=0
  · rw [zero,Nat.cast_zero,div_zero];exact worst_nonneg ..
  have span : H≤T := by
    obtain ⟨b,hb,_,cost,_⟩ := lift
    have step : 1*H≤b*H := Nat.mul_le_mul_right H hb
    rw [one_mul] at step
    exact step.trans cost
  apply le_max' (scores p T Q)
  exact mem_insert_of_mem (mem_image.mpr ⟨(H,a),mem_filter.mpr
    ⟨mem_windows.mpr ⟨by omega,span,ha,ep⟩,lift⟩,rfl⟩)

theorem worst_le {p T Q : ℕ} {L : ℝ} (nn : 0≤L)
    (cap : ∀ H a,0<H → H≤T → 0<a → a+H<p → HasAnchor p a H T Q → (pairEnergy p a H:ℝ)/H≤L) :
    worstEnergy p T Q≤L := by
  apply max'_le
  intro z hz
  rcases mem_insert.mp hz with rfl | h
  · exact nn
  obtain ⟨⟨H,a⟩,hw,rfl⟩ := mem_image.mp h
  obtain ⟨hw,anchor⟩ := mem_filter.mp hw
  obtain ⟨hh,ht,ha,ep⟩ := mem_windows.mp hw
  exact cap H a hh ht ha ep anchor

theorem worst_le_mass {p T Q B D : ℕ} (hp : p.Prime) (t : T≤B) (q : Q≤D) :
    worstEnergy p T Q≤anchorMass p B D := by
  apply worst_le (anchor_nonneg ..)
  intro H a _ _ ha ep lift
  obtain ⟨b,hb,cap,cost,u,box,congr⟩ := lift
  have step : (T:ℤ)≤B := by exact_mod_cast t
  exact anchored_energy hp ha ep ⟨b,hb,cap.trans q,cost.trans t,u,
    ⟨by linarith only [box.1,step],by linarith only [box.2,step]⟩,congr⟩

theorem worst_coarse (p T Q : ℕ) : worstEnergy p T Q≤((T:ℝ)+1)/2 := by
  apply worst_le (by positivity)
  intro H a hh ht _ _ _
  have pairs : pairEnergy p a H≤∑ s∈range (H+1),s := by
    apply sum_le_sum
    intro s _
    calc _ ≤ ∑ _i∈range s,(1:ℕ) := sum_le_sum fun i _ => by split <;> decide
         _ = s := by simp
  have double := Nat.mul_le_mul_right 2 pairs
  rw [sum_range_id_mul_two] at double
  have bound : (pairEnergy p a H:ℝ)*2≤((H:ℝ)+1)*H := by
    simpa only [Nat.add_sub_cancel,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using
      (Nat.cast_le (α:=ℝ)).mpr double
  apply (div_le_iff₀ (Nat.cast_pos.mpr hh)).mpr
  have hmul := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht : (H:ℝ)≤T) (Nat.cast_nonneg (α:=ℝ) H)
  nlinarith only [hmul,bound]

#print axioms worstEnergy
#print axioms worst_nonneg
#print axioms ratio_le_worst
#print axioms worst_le
#print axioms worst_le_mass
#print axioms worst_coarse
end
end Erdos478.AnchoredMass
