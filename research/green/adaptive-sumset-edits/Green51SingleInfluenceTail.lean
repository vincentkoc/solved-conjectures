import Green51FiniteSliceDeviation
import Green51UniformMultiplicityCap
import Green51TranslatedInfluence

/-! # Concentration for the effect of an edit at one prescribed vertex -/

open scoped Pointwise

open Finset Real Green51UniformSliceConcentration Green53BasisHoles Green51UniformSliceSpectrum Green51BalancedOmissions
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

noncomputable def regular_slice (n s D : ℕ) := (slice n s).filter fun A => row_cap A D

noncomputable def root_extension (n s D : ℕ) (A : Finset (Cube n)) : ℝ :=
  envelope (regular_slice n s D) (fun B => influence B 0) (D+1) A

noncomputable def root_center (n s D : ℕ) := extended_mean univ s (root_extension n s D)

noncomputable def unusual (n s D : ℕ) (τ : ℝ) (x : Cube n) :=
  (slice n s).filter fun A => τ≤|(influence A x:ℝ)-root_center n s D|

theorem single_zero_tail {n s D : ℕ} (room : s≤2^n) {t τ : ℝ} (tp : 0≤t) (sm : t*(D+1)≤1) :
    ((unusual n s D τ 0).card:ℝ)/((2^n).choose s:ℝ) ≤
      ((irregular_slice n s D).card:ℝ)/((2^n).choose s:ℝ)+2*exp (s*(t*(D+1))^2-t*τ) := by
  classical
  let E := (univ:Finset (Cube n))
  let S := slice n s
  let G := regular_slice n s D
  let w := fun B : Finset (Cube n) => influence B 0
  have dims : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  have diff : ∀ A∈G, ∀ B∈G,w B ≤ w A+(D+1)*(B\A).card := by
    intro A hA B hB
    obtain ⟨am,cap⟩ := mem_filter.mp hA
    have szA := (mem_powersetCard.mp am).2
    have szB := (mem_powersetCard.mp (mem_filter.mp hB).1).2
    exact capped_comparison 0 (szA.trans szB.symm) cap
  have inc : unusual n s D τ 0 ⊆ irregular_slice n s D ∪ extended_failures E s (root_extension n s D) τ := by
    intro A hA
    obtain ⟨mem,fail⟩ := mem_filter.mp hA
    by_cases reg : row_cap A D
    · have good : A∈G := mem_filter.mpr ⟨mem,reg⟩
      have eq := envelope_eq G w (D+1) diff good
      have e : root_extension n s D A=(influence A 0:ℝ) := by
        simpa only [root_extension,G,w] using congrArg (fun m : ℕ => (m:ℝ)) eq
      apply mem_union_right
      exact mem_filter.mpr ⟨mem,by simpa only [e,root_center,E] using fail⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,reg⟩)
  have cap : swap_bound E s (root_extension n s D) ((D:ℝ)+1) := by
    change swap_bound E s (fun A => (envelope G w (D+1) A:ℝ)) ((D:ℝ)+1)
    simpa only [Nat.cast_add,Nat.cast_one] using envelope_swap G w (D+1) s E
  have bound := extended_tail E s (by simpa [E,dims] using room) _ (by positivity) cap tp sm (τ:=τ)
  have cnt := (card_le_card inc).trans (card_union_le ..)
  have den : (E.powersetCard s).card = (2^n).choose s := by simp [E,dims]
  rw [den] at bound
  calc _ ≤ ((irregular_slice n s D).card+(extended_failures E s (root_extension n s D) τ).card:ℝ)/((2^n).choose s:ℝ) := by
             apply div_le_div_of_nonneg_right _ (by positivity);exact_mod_cast cnt
       _ ≤ _ := by rw [add_div];linarith only [bound]

theorem unusual_card (n s D : ℕ) (τ : ℝ) (x : Cube n) :
    (unusual n s D τ x).card=(unusual n s D τ 0).card := by
  let P := fun A : Finset (Cube n) => τ≤|(influence A 0:ℝ)-root_center n s D|
  have h := translated_count (s:=s) P x
  simpa only [unusual,P,influence_at_origin] using h

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.regular_slice
#print axioms Green51RootedSumsetInfluence.root_extension
#print axioms Green51RootedSumsetInfluence.root_center
#print axioms Green51RootedSumsetInfluence.unusual
#print axioms Green51RootedSumsetInfluence.single_zero_tail
#print axioms Green51RootedSumsetInfluence.unusual_card
