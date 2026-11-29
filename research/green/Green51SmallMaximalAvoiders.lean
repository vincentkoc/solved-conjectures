import Green51ShortenedGolayObstructions
import Green51SeventeenAffineCount
import Green51FifteenAffineOrbits
import Green51AffineMatchings

/-! # Maximality by one-point extension and the four-point case -/

open Finset Green50Downsets Green51TenDimensions Green51SixteenSites Green51PerfectColumns
open Green51SmallCompletion Green51GolayWitnesses
open scoped Classical Pointwise
namespace Green51Saturation
local notation "V" => Cube 11

def Maximal (A : Finset V) : Prop := (¬∃p,FlatAt A p) ∧
  ∀B : Finset V,A⊆B → (¬∃p,FlatAt B p) → B=A

theorem maximal_iff_degree {A : Finset V} (s : ¬∃p,FlatAt A p) :
    Maximal A ↔ (extensions A).card=0 := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  constructor
  · rintro ⟨_,maximal⟩ x hx
    obtain ⟨fresh,ok⟩ := (mem_filter.mp hx).2
    exact fresh ((maximal _ (subset_insert x A) ok) ▸ mem_insert_self x A)
  · intro none
    refine ⟨s,fun B sub safe => Subset.antisymm ?_ sub⟩
    intro x hx
    by_contra out
    exact none x (mem_filter.mpr ⟨mem_univ _,out,fun ⟨p,hp⟩ =>
      safe ⟨p,Green51FlatSections.flat_mono (insert_subset hx sub) hp⟩⟩)

theorem maximal_small {A : Finset V} (cap : A.card≤4) :
    Maximal A ↔ A.card=4 ∧ syndrome A=0 := by
  have safe : ¬∃p,FlatAt A p := by
    rintro ⟨p,W,h,inside⟩
    have := Green51AffineMatchings.five_labels A W p inside h.ge
    omega
  constructor
  · intro maximal
    by_contra fail
    have clean : Clean A := by
      intro T sub sz zero
      have le := card_le_card sub
      simp only [mem_insert,mem_singleton] at sz
      have eq := eq_of_subset_of_card_le sub (show A.card≤T.card by omega)
      subst T
      exact fail ⟨by omega,zero⟩
    obtain ⟨g,t,sub⟩ := (Green51SmallCompletion.extension_iff A).mpr clean
    have good := (Green51ElevenCone.classification _).mpr ⟨(g,t),rfl⟩
    have eq := maximal.2 _ sub good.2
    have all := eq ▸ good.1
    omega
  · rintro ⟨c,z⟩
    refine ⟨safe,fun B sub ok => ?_⟩
    by_contra diff
    have more := card_lt_card (ssubset_of_subset_of_ne sub (Ne.symm diff))
    apply ok
    exact (Green51AffineRankTest.affine_iff B (by omega)).mpr (Or.inl ⟨A,sub,Or.inl c,z⟩)

end Green51Saturation
#print axioms Green51Saturation.maximal_small
