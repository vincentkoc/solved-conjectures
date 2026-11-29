import Green51AffineExtensionCounts
import Green51SixteenExtensionCertificates
import Green51SixteenProfileEquivalence

/-! # The three affine orbits of sixteen-point avoiders in the eleven-cube -/

open Finset Green50Downsets Green51SixteenSites Green51SixteenCases Green51SixteenCertificates
open Green51SixteenPhysical Green51TenDimensions
open scoped Classical
namespace Green51SixteenOrbits
local notation "F" => ZMod 2
local notation "V" => Cube 11

def AffineCopy (B A : Finset V) : Prop :=
  ∃(g : V ≃ₗ[F] V) (t : V), B.image (fun x => g x+t)=A

theorem classification {A : Finset V} (size : A.card=16) (safe : ¬∃p,FlatAt A p) :
    (AffineCopy firstSeed A ∧ (extensions A).card=28) ∨
    (AffineCopy secondSeed A ∧ (extensions A).card=32) ∨
    (AffineCopy Green51SixteenMaximal.seed A ∧ (extensions A).card=0) := by
  have identify (B : Finset V) (count : ℕ) (bs : B.card=16) (ba : ¬∃p,FlatAt B p)
      (ten : (subsets B 10).card=(subsets A 10).card)
      (twelve : (subsets B 12).card=(subsets A 12).card) (bc : (extensions B).card=count) :
      AffineCopy B A ∧ (extensions A).card=count := by
    obtain ⟨g,t,eq⟩ := equivalent_of_counts bs size ba safe ten twelve
    exact ⟨⟨g,t,eq⟩,eq ▸ (extension_count_image B g t).symm.trans bc⟩
  have h := relation_profiles size safe
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at h
  rcases h with ⟨ten,twelve,_⟩|⟨ten,twelve,_⟩|⟨ten,twelve,_⟩
  · exact Or.inl (identify firstSeed 28 first_type.1 first_type.2.1
      (first_type.2.2.1.trans ten.symm) (first_type.2.2.2.trans twelve.symm) first_count)
  · exact Or.inr (Or.inl (identify secondSeed 32 second_type.1 second_type.2.1
      (second_type.2.2.1.trans ten.symm) (second_type.2.2.2.trans twelve.symm) second_count))
  · exact Or.inr (Or.inr (identify _ 0 third_type.1 third_type.2.1
      (third_type.2.2.1.trans ten.symm) (third_type.2.2.2.trans twelve.symm) third_count))

/-- An extension count alone determines the affine orbit. -/
theorem invariant_iff {A B : Finset V} (a : A.card=16) (b : B.card=16)
    (sa : ¬∃p,FlatAt A p) (sb : ¬∃p,FlatAt B p) :
    AffineCopy A B ↔ (extensions A).card=(extensions B).card := by
  constructor
  · rintro ⟨g,t,rfl⟩
    exact extension_count_image A g t
  · intro counts
    have common (P : Finset V) (pa : AffineCopy P A) (pb : AffineCopy P B) : AffineCopy A B := by
      obtain ⟨g,t,rfl⟩ := pa
      obtain ⟨h,u,rfl⟩ := pb
      apply equivalent_of_counts a b sa sb
      · exact (affine_subset_count P g t 10 (by decide)).trans (affine_subset_count P h u 10 (by decide)).symm
      · exact (affine_subset_count P g t 12 (by decide)).trans (affine_subset_count P h u 12 (by decide)).symm
    rcases classification a sa with ⟨ha,ac⟩|⟨ha,ac⟩|⟨ha,ac⟩ <;>
      rcases classification b sb with ⟨hb,bc⟩|⟨hb,bc⟩|⟨hb,bc⟩
    all_goals first | omega | exact common _ ha hb

theorem maximal_iff {A : Finset V} (size : A.card=16) (safe : ¬∃p,FlatAt A p) :
    (∀B : Finset V, A⊆B → (¬∃p,FlatAt B p) → B=A) ↔ AffineCopy Green51SixteenMaximal.seed A := by
  have zero : (∀B : Finset V, A⊆B → (¬∃p,FlatAt B p) → B=A) ↔ (extensions A).card=0 := by
    rw [card_eq_zero,eq_empty_iff_forall_notMem]
    constructor
    · intro maximal x hit
      obtain ⟨fresh,extsafe⟩ := (mem_filter.mp hit).2
      exact fresh (maximal _ (subset_insert x A) extsafe ▸ mem_insert_self x A)
    · intro none B sub good
      apply Subset.antisymm _ sub
      intro x hx
      by_contra fresh
      apply none x
      exact mem_filter.mpr ⟨mem_univ _,fresh,fun ⟨p,h⟩ =>
        good ⟨p,Green51FlatSections.flat_mono (insert_subset hx sub) h⟩⟩
  rw [zero,invariant_iff third_type.1 size third_type.2.1 safe,third_count,eq_comm]

end Green51SixteenOrbits
#print axioms Green51SixteenOrbits.classification
#print axioms Green51SixteenOrbits.invariant_iff
#print axioms Green51SixteenOrbits.maximal_iff
