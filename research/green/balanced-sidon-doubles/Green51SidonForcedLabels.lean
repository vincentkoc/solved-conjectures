import Green51BirthdaySumsetDimension
import Mathlib.Data.Finset.Interval

/-! # Labels forced by a prescribed subset of a Sidon double -/

open scoped Pointwise

open Finset
namespace Green51SidonThinning
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [DecidableEq G]

def unique_pairs (S : Finset G) : Prop :=
  ∀ a∈S,∀ b∈S,∀ c∈S,∀ d∈S,a≠b → a+b=c+d → a=c ∨ a=d

noncomputable def forced_labels (S U : Finset G) :=
  S.filter fun a => ∃ b∈S,a≠b ∧ a+b∈U

theorem forced_subset (S U : Finset G) : forced_labels S U⊆S := filter_subset ..

theorem forced_on_cover {S U A : Finset G} (sidon : unique_pairs S)
    (inside : A⊆S) (cover : U⊆A+A) : forced_labels S U⊆A := by
  classical
  intro a ha
  obtain ⟨ha,b,hb,ne,hit⟩ := mem_filter.mp ha
  obtain ⟨c,hc,d,hd,eq⟩ := mem_add.mp (cover hit)
  rcases sidon a ha b hb c (inside hc) d (inside hd) ne eq.symm with same|same
  · exact same ▸ hc
  · exact same ▸ hd

theorem size_forces {S U : Finset G} (covers : U⊆S+S) :
    U.card ≤ (forced_labels S U).card^2+1 := by
  classical
  let T := forced_labels S U
  have incl : U⊆insert 0 (T+T) := by
    intro y hy
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (covers hy)
    by_cases same : a=b
    · exact mem_insert.mpr (Or.inl (by simpa [←eq,same,ZModModule.add_self]))
    · have h : a+b∈U := eq ▸ hy
      have aT : a∈T := mem_filter.mpr ⟨ha,b,hb,same,h⟩
      have bT : b∈T := mem_filter.mpr ⟨hb,a,ha,Ne.symm same,by simpa [add_comm] using h⟩
      exact mem_insert.mpr (Or.inr (eq ▸ add_mem_add aT bT))
  calc
    U.card ≤ (insert 0 (T+T)).card := card_le_card incl
    _ ≤ (T+T).card+1 := card_insert_le ..
    _ ≤ _ := by simpa [T,pow_two] using Nat.add_le_add_right (show (T+T).card≤T.card*T.card from card_add_le) 1

end Green51SidonThinning

#print axioms Green51SidonThinning.unique_pairs
#print axioms Green51SidonThinning.forced_labels
#print axioms Green51SidonThinning.forced_subset
#print axioms Green51SidonThinning.forced_on_cover
#print axioms Green51SidonThinning.size_forces
