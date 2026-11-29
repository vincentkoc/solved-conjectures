import Erdos478SamplePhaseInformation
import Mathlib.Data.Nat.ModEq

/-! # Reindexing a conditional entropy by an injection preserving the observed partition -/
namespace Erdos478.WeightedInformation
open Finset SampleEntropy
noncomputable section
variable {X X' Y Z Z' : Type*} [DecidableEq X'] [DecidableEq Y] [DecidableEq Z] [DecidableEq Z']

theorem conditional_image (J : Finset X) (e : X → X') (he : Function.Injective e)
    (s : X → Z) (s' : X' → Z') (f : X' → Y)
    (same : ∀ a b,s' (e a)=s' (e b) ↔ s a=s b) :
    conditionalTotal (J.image e) s' f=conditionalTotal J s (fun x => f (e x)) := by
  have partEq (x : X) : part (J.image e) s' (s' (e x))=(part J s (s x)).image e := by
    unfold part
    rw [filter_image]
    congr 1
    exact filter_congr fun a _ => same a x
  rw [conditional_sum,conditional_sum,sum_image (fun _ _ _ _ eq => he eq)]
  apply sum_congr rfl
  intro x _
  rw [partEq]
  simp only [information,freq,filter_image,card_image_of_injective _ he]

theorem phase_shift_le (J I : Finset ℕ) (m j : ℕ) (f : ℕ → Y)
    (inside : ∀ n∈J,n+j∈I) :
    conditionalTotal J (fun n => n%m) (fun n => f (n+j))≤conditionalTotal I (fun n => n%m) f := by
  let e (n : ℕ) := n+j
  have eq := conditional_image J e (fun _ _ eq => Nat.add_right_cancel eq)
    (fun n => n%m) (fun n => n%m) f (fun a b => Nat.ModEq.add_iff_right (Nat.ModEq.refl j))
  rw [←eq]
  apply conditionalTotal_mono
  rintro _ hy
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hy
  exact inside n hn

#print axioms phase_shift_le
end
end Erdos478.WeightedInformation
