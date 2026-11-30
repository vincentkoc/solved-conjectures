import Erdos722LinearCyclicSubpackings
import Erdos722RefinementOrbitCover
import Erdos722HananiFour
import Erdos722ProjectiveSublines

/-! On every sufficiently large order carrying a canonical Steiner system at
block size twice its rank, a linear interval of powers gives disjoint copies.
Hanani's four-point spectrum and the six-point sublines give nonempty families. -/
namespace Erdos722.CriticalDirections
open Finset Equiv Equiv.Perm Filter BlockRefinements
open scoped Classical
noncomputable section

def intervalLength (r v : ℕ) := v/(directionCost r+1)

def packedInterval (v r : ℕ) (D : Finset (Finset (Fin v))) : Prop :=
  ∃ f : Perm (Fin v),f.IsCycle ∧ f.support=univ ∧ powerCopy D f 0=D ∧
    (∀ i,(powerCopy D f i).IsBlockDesign r (2*r)) ∧
    ∀ i j : ℕ,i<j → j ≤ intervalLength r v → Disjoint (powerCopy D f i) (powerCopy D f j)

theorem canonical_power_interval {v r : ℕ} (hr : 1≤r) (large : orderFloor r≤v)
    {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign r (2*r)) : packedInterval v r D := by
  have b := (max_le_iff.mp large).1
  have vl : 2≤v := by omega
  have positive := directionCost_pos hr
  have short : intervalLength r v < v := Nat.div_lt_self (by omega) (by omega)
  have room : intervalLength r v * directionCost r≤v :=
    (Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.div_mul_le_self ..)
  have thin (A) (ha : A∈D) (B) (hb : B∈D) (ne : A≠B) : (A∩B).card<r := by
    by_contra! meet
    exact ne (unique_carrier design meet ha hb inter_subset_left inter_subset_right)
  obtain ⟨f,fc,fs,apart⟩ := critical_power_interval hr D design.1 thin (finRotate v)
    (isCycle_finRotate_of_le vl) (support_finRotate_of_le vl) (by simpa using large)
    (by simpa using short) (by simpa using room)
  exact ⟨f,fc,fs,powerCopy_zero D f,
    fun i => RefinementPacking.relabel_design design (f^i),apart⟩

theorem canonical_interval_card {v r : ℕ} (hr : 1≤r) (large : orderFloor r≤v)
    {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign r (2*r)) :
    ∃ f : Perm (Fin v),f.IsCycle ∧ f.support=univ ∧
      ((range (intervalLength r v+1)).image (powerCopy D f)).card=intervalLength r v+1 ∧
      ∀ i j : ℕ,i<j → j ≤ intervalLength r v → Disjoint (powerCopy D f i) (powerCopy D f j) := by
  obtain ⟨f,cy,full,_,_,apart⟩ := canonical_power_interval hr large design
  have lower := (max_le_iff.mp large).1
  obtain ⟨T,_,tr⟩ := exists_subset_card_eq (s:= (univ : Finset (Fin v)))
    (show r≤(univ : Finset (Fin v)).card by simp; omega)
  obtain ⟨A,⟨ha,_⟩,_⟩ := design.2 T tr
  have present (i : ℕ) : (powerCopy D f i).Nonempty :=
    ⟨_,mem_map.mpr ⟨A,ha,rfl⟩⟩
  have diff {i j : ℕ} (ij : i<j) (jh : j ≤ intervalLength r v) : powerCopy D f i ≠ powerCopy D f j := by
    intro same
    have h := apart i j ij jh
    rw [same] at h
    exact (present j).ne_empty ((disjoint_self_iff_empty _).mp h)
  refine ⟨f,cy,full,?_,apart⟩
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eqv
  have il := mem_range.mp hi
  have jl := mem_range.mp hj
  rcases lt_trichotomy i j with lt | eq | gt
  · exact (diff lt (by omega) eqv).elim
  · exact eq
  · exact (diff gt (by omega) eqv.symm).elim

theorem canonical_power_intervals {r : ℕ} (hr : 1≤r) :
    ∀ᶠ v : ℕ in atTop,∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r) → packedInterval v r D := by
  filter_upwards [eventually_ge_atTop (orderFloor r)] with v large
  exact fun _ des => canonical_power_interval hr large des

def intervalSpectrum (v r : ℕ) : Prop :=
  (∃ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r)) ∧
  ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r) → packedInterval v r D

theorem four_point_interval_spectrum :
    ∀ᶠ v : ℕ in atTop,(v%12=1 ∨ v%12=4) → intervalSpectrum v 2 := by
  filter_upwards [canonical_power_intervals (r:=2) (by decide)] with v law
  exact fun res => ⟨Quartet.hanani res,law⟩

theorem four_point_interval_iff :
    ∀ᶠ v : ℕ in atTop,intervalSpectrum v 2 ↔ v%12=1 ∨ v%12=4 := by
  filter_upwards [four_point_interval_spectrum,eventually_ge_atTop 1] with v obtainDesign positive
  exact ⟨fun h => (Quartet.hanani_iff positive).mp h.1,obtainDesign⟩

theorem six_point_subline_intervals :
    ∀ᶠ d : ℕ in atTop,intervalSpectrum (5^d+1) 3 := by
  have grow : Tendsto (fun d : ℕ => 5^d+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with d hd
    have := Nat.lt_pow_self (n:=d) (by decide : 1<5)
    omega
  filter_upwards [grow.eventually (canonical_power_intervals (r:=3) (by decide)),
    eventually_gt_atTop 0] with d law hd
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact ⟨by simpa using Sublines.exists_prime_power_subline_design 5 1 d (by decide) hd,law⟩

#print axioms intervalLength
#print axioms packedInterval
#print axioms canonical_power_interval
#print axioms canonical_interval_card
#print axioms canonical_power_intervals
#print axioms intervalSpectrum
#print axioms four_point_interval_spectrum
#print axioms four_point_interval_iff
#print axioms six_point_subline_intervals
end
end Erdos722.CriticalDirections
