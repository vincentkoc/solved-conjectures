import Green51FifteenRelationSpectrum
import Green51SparseWordIsometries
import Green51SixteenRelationTypes
import Green51AffineSubsetCounts

/-! # Relation codes of the fifteen-point sets in the eleven-cube -/
open Finset Green50Downsets Green50Sharp Green51TenDimensions Green51PerfectColumns
open Green51ShortenedColumns Green51ShortenedCompletions Green51ShortenedProfiles
open Green51ExtensionFibres Green51SixteenPhysical Green51SparseWordTypes
namespace Green51FifteenPhysical
local notation "F" => ZMod 2
local notation "V" => Cube 11
local notation "mu" => Green51ShortenedProfiles.multiplicity

def Profile (A : Finset V) {n : ℕ} (C : Submodule F (Cube n)) : Prop :=
  ((subsets A 8).card=15 ∧ Signature C 4 10 0) ∨
  ((subsets A 8).card=7 ∧ Signature C 3 10 0) ∨
  ((subsets A 8).card=6 ∧ Signature C 3 12 1) ∨
  ((subsets A 8).card=5 ∧ Signature C 3 10 2)

private theorem profiles {n : ℕ} (len : n=15) (C : Submodule F (Cube n))
    (rank : 3≤Module.finrank F C) (even : ∀z:C,2∣(supp z.val).card)
    (dist : ∀z:C,z≠0 → 8≤(supp z.val).card) :
    (mu C 8=15 ∧ Signature C 4 10 0) ∨ (mu C 8=7 ∧ Signature C 3 10 0) ∨
    (mu C 8=6 ∧ Signature C 3 12 1) ∨ (mu C 8=5 ∧ Signature C 3 10 2) := by
  classical
  subst n
  have wt (x:C) (hx:x≠0) : (supp x.val).card∈({8,10,12,14}:Finset ℕ) := by
    have hi := (supp x.val).card_le_univ.trans_eq (show Fintype.card (Fin 15)=15 by simp)
    have lo := dist x hx
    have ev := even x
    simp only [mem_insert,mem_singleton]
    omega
  have ex (j) (h : mu C j=0) (x:C) : (supp x.val).card≠j := by
    intro eq
    have pos : 0 < mu C j := card_pos.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
    omega
  have hp := Green51FifteenProfiles.spectrum C rank (by
    intro x
    by_cases z : x=0
    · change (supp x.val).card∈({0,8,10,12,14}:Finset ℕ);simp [z,supp]
    · exact mem_insert_of_mem (wt x z))
  simp only [mem_insert,mem_singleton,Prod.mk.injEq] at hp
  rcases hp with ⟨r,a,b,c,d⟩|⟨r,a,b,c,d⟩|⟨r,a,b,c,d⟩|⟨r,a,b,c,d⟩
  · refine Or.inl ⟨a,r,b,?_⟩
    intro x nz;have h := wt x nz;have c' := ex 12 c x;have d' := ex 14 d x
    simp only [mem_insert,mem_singleton] at h;omega
  · refine Or.inr (Or.inl ⟨a,r,b,?_⟩)
    intro x nz;have h := wt x nz;have c' := ex 12 c x;have d' := ex 14 d x
    simp only [mem_insert,mem_singleton] at h;omega
  · refine Or.inr (Or.inr (Or.inl ⟨a,r,c,?_⟩))
    intro x nz;have h := wt x nz;have b' := ex 10 b x;have d' := ex 14 d x
    simp only [mem_insert,mem_singleton] at h;omega
  · refine Or.inr (Or.inr (Or.inr ⟨a,r,b,?_⟩))
    intro x nz;have h := wt x nz;have c' := ex 12 c x;have d' := ex 14 d x
    simp only [mem_insert,mem_singleton] at h;omega

theorem presentation {A : Finset V} (size : A.card=15) (avoid : ¬∃p,FlatAt A p) :
    ∃a : Fin 15 ↪ V,univ.image a=A ∧ Profile A (Green51SimplexSection.augmented a).ker := by
  classical
  rw [←size]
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
  have rank : 3≤Module.finrank F P.ker := by
    have h := P.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le P.range
    rw [show Module.finrank F (F×V)=12 by simp [Cube,Module.finrank_prod]] at b
    rw [show Module.finrank F (Cube A.card)=A.card by simp [Cube]] at h
    omega
  have hp := profiles size P.ker rank (fun z => parity z.val z.property) dist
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
  refine ⟨a,?_,?_⟩
  · ext x
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact (A.equivFin.symm i).property
    · intro hx
      exact mem_image.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (A.equivFin.symm_apply_apply _)⟩
  · rw [pa]
    unfold Profile
    rw [subsets_count A P ev (by decide : 2∣8)]
    exact hp

theorem equivalent_iff {A B : Finset V} (ca : A.card=15) (cb : B.card=15)
    (sa : ¬∃p,FlatAt A p) (sb : ¬∃p,FlatAt B p) :
    (∃(g : V ≃ₗ[F] V) (t : V),A.image (fun x => g x+t)=B) ↔ (subsets A 8).card=(subsets B 8).card := by
  constructor
  · rintro ⟨g,t,rfl⟩
    exact (affine_subset_count A g t 8 (by decide)).symm
  · intro eq
    obtain ⟨a,ar,pa⟩ := presentation ca sa
    obtain ⟨b,br,pb⟩ := presentation cb sb
    have codes : Green51AffineCodeOrbits.Equivalent (Green51SimplexSection.augmented a).ker
        (Green51SimplexSection.augmented b).ker := by
      rcases pa with ⟨a₀,A₀⟩|⟨a₁,A₁⟩|⟨a₂,A₂⟩|⟨a₃,A₃⟩ <;>
        rcases pb with ⟨b₀,B₀⟩|⟨b₁,B₁⟩|⟨b₂,B₂⟩|⟨b₃,B₃⟩
      all_goals first
        | omega
        | exact Green51SparseWordTypes.same_signature (by decide : (10:ℕ)≠0) (by decide : 0≤2) A₀ B₀
        | exact Green51SparseWordTypes.same_signature (by decide : (10:ℕ)≠0) (by decide : 0≤2) A₁ B₁
        | exact Green51SparseWordTypes.same_signature (by decide : (12:ℕ)≠0) (by decide : 1≤2) A₂ B₂
        | exact Green51SparseWordTypes.same_signature (by decide : (10:ℕ)≠0) (by decide : 2≤2) A₃ B₃
    obtain ⟨g,t,hit⟩ := (Green51AffineCodeOrbits.orbit_iff (0:Fin 15) a b a.injective).mpr codes
    exact ⟨g,t,by simpa only [ar,br] using hit⟩

end Green51FifteenPhysical
#print axioms Green51FifteenPhysical.equivalent_iff
