import Green53SpecialRowPins
import Green53PinnedRowFamilies
import Green53RelativeRelationSieve
import Green53DirectionCapTrials
import Green53ShortCapVolumes

/-! # A uniform rank condition for the ordinary and sheared rows -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

def with_pair {K n : ℕ} (o : Option (Fin K)) (b : Fin K → Frame n) (i : Fin K) : Frame n :=
  if some i=o then (b i).trans (pair_shear n) else b i

def fixed_part {K : ℕ} (n : ℕ) (o : Option (Fin K)) (i : Fin K) : Finset (Fin n) :=
  if some i=o then baseline n else ∅

def core_at {K : ℕ} (n : ℕ) (o : Option (Fin K)) := labelled_sites (fixed_part n o)

theorem core_at_card {K : ℕ} (n : ℕ) (o : Option (Fin K)) : (core_at n o).card ≤ n/2 := by
  rw [core_at,sites_card]
  cases o with
  | none => simp [fixed_part]
  | some i =>
    have each (j : Fin K) : (fixed_part n (some i) j).card = if j=i then n/2 else 0 := by
      by_cases e : j=i <;> simp [fixed_part,e,baseline_card]
    simp [each]

theorem with_pair_involutive {K n : ℕ} (o : Option (Fin K)) :
    Function.Involutive (with_pair (n:=n) o) := by
  intro b
  funext i
  apply LinearEquiv.ext
  intro x
  by_cases e : some i=o
  · simp only [with_pair,e,if_true,LinearEquiv.trans_apply]
    exact (pair_shear n).left_inv _
  · simp [with_pair,e]

def clean_layout {K n : ℕ} (b : Fin K → Frame n) (D r : ℕ) : Prop :=
  (∀ o : Option (Fin K), relative_independence (readings (with_pair o b)) (core_at n o) D) ∧
    b ∉ collision_frames K (near_words n r)

end Green53PairedComplements

#print axioms Green53PairedComplements.with_pair
#print axioms Green53PairedComplements.fixed_part
#print axioms Green53PairedComplements.core_at
#print axioms Green53PairedComplements.core_at_card
#print axioms Green53PairedComplements.with_pair_involutive
#print axioms Green53PairedComplements.clean_layout
