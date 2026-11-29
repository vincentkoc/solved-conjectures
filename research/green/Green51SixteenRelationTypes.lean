import Green51SixteenRelationWeights
import Green51ZeroSumSubsetCounts
import Green51SixteenCodeIsometries
import Green51ElevenAffineTest
import Green51AffineRankTest

/-! # The three possible physical relation profiles at sixteen labels -/
open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PerfectColumns Green51PairedTypes
open Green51ShortenedColumns Green51ShortenedCompletions Green51ShortenedProfiles Green51ExtensionFibres
open Green51SeventeenSpectrum Green51ElevenDeletions
namespace Green51SixteenPhysical
local notation "F" => ZMod 2
local notation "V" => Cube 11

private theorem words {n : ℕ} (len : n=16) (C : Submodule F (Cube n))
    (rank : 4≤Module.finrank F C) (even : ∀ z:C,2∣(supp z.val).card)
    (dist : ∀ z:C,z≠0 → 8≤(supp z.val).card) (no : Green51ShortenedProfiles.multiplicity C 16=0) :
    Module.finrank F C=4 ∧ (∀x:C,x≠0 → (supp x.val).card∈({8,10,12,14}:Finset ℕ)) ∧
    (Green51ShortenedProfiles.multiplicity C 10,Green51ShortenedProfiles.multiplicity C 12,
      Green51ShortenedProfiles.multiplicity C 14)∈({(0,0,0),(0,2,0),(4,0,0)}:Finset (ℕ×ℕ×ℕ)) := by
  classical
  subst n
  have wt (x : C) (hx : x≠0) : (supp x.val).card∈({8,10,12,14}:Finset ℕ) := by
    have lo := dist x hx
    have hi : (supp x.val).card≤16 := (supp x.val).card_le_univ.trans_eq (by simp)
    have ev := even x
    have nq : (supp x.val).card≠16 := by
      intro bad
      have h : 0<Green51ShortenedProfiles.multiplicity C 16 := card_pos.mpr
        ⟨x,mem_filter.mpr ⟨mem_univ _,bad⟩⟩
      omega
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨dim,profile⟩ := Green51SixteenProfiles.spectrum C rank (by
    intro x
    by_cases z : x=0
    · change (supp x.val).card∈({0,8,10,12,14}:Finset ℕ)
      simp [z,supp]
    · exact mem_insert_of_mem (wt x z))
  exact ⟨dim,wt,profile⟩

/-- The weights and multiplicities that distinguish the three possible presentations. -/
def Profile (A : Finset V) {n : ℕ} (C : Submodule F (Cube n)) : Prop :=
  ((subsets A 10).card=0 ∧ (subsets A 12).card=0 ∧ Green51ColumnWeights.Signature C 10 0) ∨
  ((subsets A 10).card=0 ∧ (subsets A 12).card=2 ∧ Green51ColumnWeights.Signature C 12 2) ∨
  ((subsets A 10).card=4 ∧ (subsets A 12).card=0 ∧ Green51ColumnWeights.Signature C 10 4)

theorem presentation {A : Finset V} (size : A.card=16) (avoid : ¬∃p,FlatAt A p) :
    ∃a : Fin 16 ↪ V,univ.image a=A ∧ (subsets A 14).card=0 ∧ Profile A (Green51SimplexSection.augmented a).ker := by
  classical
  rw [←size]
  have hz := (affine_test A (by omega)).mp avoid
  have free (T : Finset V) (sub : T⊆A) (sz : T.card=4 ∨ T.card=6) : (∑x∈T,x)≠0 :=
    fun z => avoid ((Green51AffineRankTest.affine_iff A (by omega)).mpr (Or.inl ⟨T,sub,sz,z⟩))
  obtain ⟨P,eval,parity,kernel,_⟩ := Green51SparseDimensions.even_pair_columns A free
  have ev (z) : P z=(((supp z).card:F),syndrome (selected A z)) := by
    rw [eval]
    apply Prod.ext
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_sum,selected,syndrome,Finset.sum_map]
      rfl
  have dist (c : P.ker) (nz : c≠0) : 8≤(supp c.val).card := by
    have e := parity c.val c.property
    by_contra! small
    exact nz (Subtype.ext (kernel c.val (by omega) c.property))
  have rank : 4≤Module.finrank F P.ker := by
    have h := P.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le P.range
    rw [show Module.finrank F (F×V)=12 by simp [Cube,Module.finrank_prod]] at b
    rw [show Module.finrank F (Cube A.card)=A.card by simp [Cube]] at h
    omega
  have no : Green51ShortenedProfiles.multiplicity P.ker 16=0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro z hit
    have sz := (mem_filter.mp hit).2
    have hs : selected A z.val∈sixteens A := mem_filter.mpr
      ⟨mem_powersetCard.mpr ⟨selected_sub ..,(selected_card ..).trans sz⟩,
       congrArg Prod.snd ((ev z.val).symm.trans z.property)⟩
    rw [hz.2] at hs
    exact notMem_empty _ hs
  obtain ⟨dim,wt,hp⟩ := words size P.ker rank (fun z => parity z.val z.property) dist no
  let a : Fin A.card ↪ V :=
    ⟨fun i => (A.equivFin.symm i).val,Subtype.val_injective.comp A.equivFin.symm.injective⟩
  have pa : Green51SimplexSection.augmented a=P := by
    apply LinearMap.ext
    intro z
    rw [eval]
    simp only [Green51SimplexSection.augmented,Fintype.linearCombination_apply,supp,sum_filter]
    apply sum_congr rfl
    intro i _
    rcases (show ∀u:F,u=0 ∨ u=1 from by decide +kernel) (z i) with v|v <;> simp [v,a]
  refine ⟨a,?_,?_,?_⟩
  · ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (A.equivFin.symm i).property
    · intro hx
      exact mem_image.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (A.equivFin.symm_apply_apply _)⟩
  · rw [subsets_count A P ev (by decide : 2∣14)]
    simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hp
    omega
  · rw [pa]
    unfold Profile
    rw [subsets_count A P ev (by decide : 2∣10),subsets_count A P ev (by decide : 2∣12)]
    exact three_signatures P.ker dim wt hp

theorem relation_profiles {A : Finset V} (size : A.card=16) (avoid : ¬∃p,FlatAt A p) :
    ((subsets A 10).card,(subsets A 12).card,(subsets A 14).card)∈
      ({(0,0,0),(0,2,0),(4,0,0)}:Finset (ℕ×ℕ×ℕ)) := by
  obtain ⟨a,_,zero,hp⟩ := presentation size avoid
  simp only [mem_insert,mem_singleton,Prod.mk.injEq,zero]
  rcases hp with ⟨h,k,_⟩|⟨h,k,_⟩|⟨h,k,_⟩ <;> simp [h,k]

end Green51SixteenPhysical
#print axioms Green51SixteenPhysical.presentation
#print axioms Green51SixteenPhysical.relation_profiles
