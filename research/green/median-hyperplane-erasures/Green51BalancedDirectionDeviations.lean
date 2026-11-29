import Green51MatchedPairDeviations
import Green51FixedSizeDirectionTails

/-! # Fluctuations of each nonzero sum in a fixed-size part -/

open scoped Pointwise

open Finset Real Green35SidonRounding Green50Downsets Green51PopularLayers Green51SparseExtraction
open Green51SparseReliability Green51PartitionFailure
open scoped Classical Pointwise
namespace Green51PartitionConcentration

theorem balanced_direction_deviation {n : ℕ} (A : Finset (Cube n)) (C : Finset A) (z : Cube n)
    (nz : z≠0) (cp : 0 < C.card) (proper : C.card < A.card)
    (v u : ℝ) (vp : 0 ≤ v) (small : v ≤ 1/2) :
    let p : ℝ := C.card/A.card
    perm_fraction A (fun g => 2*u ≤ |((representatives (relabel_cell A g C) z).card:ℝ)-
      p^2*(representatives A z).card|) ≤
      (A.card+1:ℝ)*2*exp (v^2*p^2*(representatives A z).card-v*u) := by
  intro p
  obtain ⟨i,hi⟩ : ∃ i,z i≠0 := by
    by_contra! allzero
    exact nz (funext allzero)
  have zi : z i=1 := (show ∀ a : ZMod 2,a≠0 → a=1 by decide) _ hi
  let E := edgeStarts A z i
  let m := (E.card:ℝ)*p^2
  have size : 2*(E.card:ℝ)=(representatives A z).card := by exact_mod_cast edge_size A z i zi
  have mass : (∑ x∈E,∏ _y∈ends z x,p)=m := by
    calc _ = ∑ _x∈E,p^2 := by
             apply sum_congr rfl
             intro x _
             have ne : x≠z+x := fun eq => nz (add_right_cancel
               (show z+x=0+x by simpa only [zero_add] using eq.symm))
             simp [ends,ne,pow_two]
         _ = _ := by simp [m]
  have hk : 0 < (A.card:ℝ) := by exact_mod_cast cp.trans proper
  have hpp : p∈Set.Icc 0 1 := ⟨div_nonneg (by positivity) hk.le,(div_le_one hk).mpr (by exact_mod_cast proper.le)⟩
  let R := fun B : Finset (Cube n) => 2*u ≤ |((representatives B z).card:ℝ)-p^2*(representatives A z).card|
  have integral : expect A (fun _ => p) (fun B => @ite ℝ (R B) (Classical.propDecidable (R B)) 1 0) =
      match_bad A (fun _ => p) E (ends z) m u := by
    unfold match_bad
    apply expect_on_subsets
    intro B sub
    have twice : 2*(groupCount E (ends z) B:ℝ)=(representatives B z).card := by
      exact_mod_cast sampled_edge_count A B sub z i zi
    have agree : R B ↔ u ≤ |(groupCount E (ends z) B:ℝ)-m| := by
      dsimp [R,m]
      rw [←twice,←size,show 2*(groupCount E (ends z) B:ℝ)-p^2*(2*(E.card:ℝ))=
          2*((groupCount E (ends z) B:ℝ)-(E.card:ℝ)*p^2) by ring,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact mul_le_mul_iff_right₀ (by norm_num : (0:ℝ)<2)
    by_cases yes : R B
    · simp [yes,agree.mp yes]
    · simp [yes,mt agree.mpr yes]
  have bound := matching_deviation A (fun _ => p) (fun _ _ => hpp) E (ends z)
    (edge_inside A z i) (edge_disjoint A z i zi) v u vp small
  dsimp only at bound
  rw [mass] at bound
  calc _ = slice_rate A C.card R := fraction_cell A C R
       _ ≤ (A.card+1:ℝ)*match_bad A (fun _ => p) E (ends z) m u := by
         rw [←integral]
         exact from_independent A cp proper R
       _ ≤ (A.card+1:ℝ)*(2*exp (2*v^2*m-v*u)) := mul_le_mul_of_nonneg_left bound (by positivity)
       _ = (A.card+1:ℝ)*2*exp (v^2*p^2*(representatives A z).card-v*u) := by
         rw [←size]
         have eq' : 2*v^2*m=v^2*p^2*(2*(E.card:ℝ)) := by dsimp [m];ring
         rw [eq',mul_assoc ((A.card:ℝ)+1)]

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.balanced_direction_deviation
