import Erdos722InvolutionPackingLaw
import Erdos722CanonicalRegularProbability
import Erdos722HananiFour
import Erdos722ProjectiveSublines

/-! The zero-atom law on the canonical point set. Hanani's four-point spectrum
and Witt's subfield-line construction give two unconditional infinite families. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology Equiv RegularPoisson HigherRegularPacking BlockRefinements
open scoped Classical
noncomputable section

theorem canonical_matching_bound {v r : ℕ} (rank : 2≤r) (even : 2∣v) (large : 8*(2*r)≤v)
    {D : Finset (Finset (Fin v))} (design : D.IsBlockDesign r (2*r)) :
    |matchingFraction D-Real.exp (-(boundaryMean r 1))|≤packingError v r := by
  let : NeZero v := ⟨by omega⟩
  let : Group (Fin v) := inferInstanceAs (Group (Multiplicative (Fin v)))
  have thin (A) (a : A∈D) (B) (b : B∈D) (ne : A≠B) : (A∩B).card<r := by
    by_contra! meet
    exact ne (unique_carrier design meet a b inter_subset_left inter_subset_right)
  have count : (2*r).choose r*D.card=v.choose r := by simpa using IntegralDesign.flag_count design ∅ (by simp)
  have cov : coverage D r (2*r)=1 := by
    dsimp only [coverage]
    rw [Fintype.card_fin]
    apply (div_eq_one_iff_eq (by exact_mod_cast (Nat.choose_pos (by omega : r≤v)).ne')).mpr
    exact_mod_cast (Nat.mul_comm ..).trans count
  have bound := matching_avoidance_bound rank D design.1 thin (by simpa only [Fintype.card_fin] using even)
    (by simpa only [Fintype.card_fin] using large)
  simpa only [cov,Fintype.card_fin] using bound

theorem disjoint_matching_of_positive {X : Type*} [Fintype X] [DecidableEq X] (D : Finset (Finset X))
    (positive : 0<matchingFraction D) :
    ∃ p : Perm X,p^2=1 ∧ (∀ x,p x≠x) ∧ Disjoint D (D.map p.finsetCongr.toEmbedding) := by
  let good := (matchingSet X).filter (fun p => avoids D p 1)
  have gp : 0<(good.card:ℝ) := by
    by_contra! z
    have eq : good.card=0 := Nat.cast_eq_zero.mp (le_antisymm z (Nat.cast_nonneg _))
    change 0<(good.card:ℝ)/(matchingSet X).card at positive
    simp only [eq,Nat.cast_zero,zero_div,lt_self_iff_false] at positive
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.cast_pos.mp gp)
  obtain ⟨ok,avoid⟩ := mem_filter.mp hp
  obtain ⟨sq,free⟩ := (mem_filter.mp ok).2
  refine ⟨p,sq,free,?_⟩
  have h := (avoids_iff_disjoint D p 1).mp avoid
  have id : (1:Perm X).finsetCongr=Equiv.refl (Finset X) := by
    apply Equiv.ext
    intro A
    exact Finset.map_refl
  rw [id] at h
  simpa only [Equiv.refl_toEmbedding,Finset.map_refl] using h

theorem canonical_matching_law {r : ℕ} (rank : 2≤r) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,2∣v → ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r) →
      |matchingFraction D-Real.exp (-(boundaryMean r 1))|<ε ∧
      ∃ p : Perm (Fin v),p^2=1 ∧ (∀ x,p x≠x) ∧ Disjoint D (D.map p.finsetCongr.toEmbedding) := by
  have pos := Real.exp_pos (-(boundaryMean r 1))
  have lim := (packing_error_vanish (by omega : 0<r)).eventually_lt_const (lt_min ep pos)
  filter_upwards [lim,eventually_ge_atTop (8*(2*r))] with v small large
  intro even D des
  have bound := (canonical_matching_bound rank even large des).trans_lt small
  have left := (lt_min_iff.mp bound).1
  have right := (lt_min_iff.mp bound).2
  exact ⟨left,disjoint_matching_of_positive D (by linarith only [(abs_lt.mp right).1])⟩

def matchingProfile (v r : ℕ) (c ε : ℝ) : Prop :=
  (∃ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r)) ∧
  ∀ D : Finset (Finset (Fin v)),D.IsBlockDesign r (2*r) →
    |matchingFraction D-Real.exp (-c)|<ε ∧
    ∃ p : Perm (Fin v),p^2=1 ∧ (∀ x,p x≠x) ∧ Disjoint D (D.map p.finsetCongr.toEmbedding)

theorem four_point_matching_spectrum {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ v : ℕ in atTop,v%12=4 → matchingProfile v 2 (1/3) ε := by
  filter_upwards [canonical_matching_law (r:=2) (by decide) ep] with v law
  intro residue
  refine ⟨Quartet.hanani (Or.inr residue),?_⟩
  have even : 2∣v := by omega
  have c : boundaryMean 2 1=1/3 := by norm_num [boundaryMean,Nat.choose]
  simpa only [c] using law even

theorem six_point_matching_subline {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ d : ℕ in atTop,matchingProfile (5^d+1) 3 (3/20) ε := by
  have grow : Tendsto (fun d : ℕ => 5^d+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    filter_upwards [eventually_ge_atTop m] with d hd
    have := Nat.lt_pow_self (n:=d) (by decide : 1<5)
    omega
  filter_upwards [grow.eventually (canonical_matching_law (r:=3) (by decide) ep),eventually_gt_atTop 0] with d law hd
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨by simpa using Sublines.exists_prime_power_subline_design 5 1 d (by decide) hd,?_⟩
  have even : 2∣5^d+1 := by
    have odd := (show Odd (5:ℕ) by decide).pow (n:=d)
    obtain ⟨w,hw⟩ := odd
    exact ⟨w+1,by omega⟩
  have c : boundaryMean 3 1=3/20 := by norm_num [boundaryMean,Nat.choose]
  simpa only [c] using law even

#print axioms canonical_matching_bound
#print axioms disjoint_matching_of_positive
#print axioms canonical_matching_law
#print axioms matchingProfile
#print axioms four_point_matching_spectrum
#print axioms six_point_matching_subline
end
end Erdos722.PrescribedInvolution
