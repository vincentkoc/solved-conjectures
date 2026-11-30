import Green51SidonForcedLabels

/-! # Exact finite exclusions in the two halves of a Sidon seed -/

open scoped Pointwise

open Finset
namespace Green51SidonThinning
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]

theorem middle_mass (s : ℕ) : 2^s≤(s+1)*s.choose (s/2) := calc
  _ = ∑ i∈range (s+1),s.choose i := (Nat.sum_range_choose s).symm
  _ ≤ ∑ _i∈range (s+1),s.choose (s/2) := sum_le_sum fun i _ => Nat.choose_le_middle i s
  _ = _ := by simp

noncomputable def bad_parts (S U : Finset G) : Finset (Finset G) :=
  Icc (forced_labels S U) S ∪ (S\forced_labels S U).powerset

theorem bad_parts_count (S U : Finset G) : (bad_parts S U).card ≤ 2*2^(S.card-(forced_labels S U).card) := by
  classical
  have h := forced_subset S U
  simpa [bad_parts,card_Icc_finset h,card_sdiff_of_subset h,two_mul] using
    card_union_le (Icc (forced_labels S U) S) (S\forced_labels S U).powerset

theorem avoids_both {S U A : Finset G} (sidon : unique_pairs S) (sub : A⊆S)
    (good : A∉bad_parts S U) : (¬U⊆A+A) ∧ ¬U⊆(S\A)+(S\A) := by
  classical
  constructor
  · intro cover
    exact good (mem_union_left _ (mem_Icc.mpr ⟨forced_on_cover sidon sub cover,sub⟩))
  · intro cover
    have forced := forced_on_cover sidon (show S\A⊆S from sdiff_subset) cover
    apply good
    apply mem_union_right
    apply mem_powerset.mpr
    intro x hx
    exact mem_sdiff.mpr ⟨sub hx,fun h => (mem_sdiff.mp (forced h)).2 hx⟩

end Green51SidonThinning

#print axioms Green51SidonThinning.middle_mass
#print axioms Green51SidonThinning.bad_parts
#print axioms Green51SidonThinning.bad_parts_count
#print axioms Green51SidonThinning.avoids_both
