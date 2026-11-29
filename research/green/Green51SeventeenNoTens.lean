import Green51ElevenAffineTest

/-! # A seventeen-point avoiding set has no ten-point relation -/

open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PerfectColumns Green51PairedTypes
open Green51ShortenedColumns Green51ShortenedCompletions Green51ShortenedProfiles Green51ExtensionFibres
open Green51SeventeenSpectrum
namespace Green51ElevenDeletions
local notation "F" => ZMod 2
local notation "V" => Cube 11

private theorem counts {n : ℕ} (len : n=17) (C : Submodule F (Cube n))
    (r : 5≤Module.finrank F C) (even : ∀ z:C,2∣(supp z.val).card)
    (dist : ∀ z:C,z≠0 → 8≤(supp z.val).card) (no : Green51ShortenedProfiles.multiplicity C 16=0) :
    Green51ShortenedProfiles.multiplicity C 10=0 := by
  subst n
  have h := (Green51SeventeenProfiles.profiles C r even dist).2
  simp only [no,mem_insert,mem_singleton,Prod.mk.injEq] at h
  omega

theorem no_tens {A : Finset V} (size : A.card=17) (avoid : ¬∃p,FlatAt A p) : tens A=∅ := by
  classical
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
  have rank : 5≤Module.finrank F P.ker := by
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
  have ht := counts size P.ker rank (fun z => parity z.val z.property) dist no
  apply eq_empty_iff_forall_notMem.mpr
  intro T hit
  obtain ⟨mem,hzero⟩ := mem_filter.mp hit
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp mem
  obtain ⟨w,hw⟩ := selected_onto A sub
  have cnt : (supp w).card=10 := (selected_card A w).symm.trans ((congrArg card hw).trans sz)
  have ker : P w=0 := by rw [ev,cnt,hw,hzero];decide
  have mem : (⟨w,ker⟩:P.ker)∈univ.filter (fun z:P.ker => (supp z.val).card=10) :=
    mem_filter.mpr ⟨mem_univ _,cnt⟩
  exact notMem_empty _ (card_eq_zero.mp ht ▸ mem)

end Green51ElevenDeletions
#print axioms Green51ElevenDeletions.no_tens
