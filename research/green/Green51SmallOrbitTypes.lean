import Green51SmallCodeProfiles
import Green51FifteenAffineOrbits
import Green51SixteenProfileEquivalence

/-! # Affine types at thirteen and fourteen points -/

open Finset Green50Downsets Green50Sharp Green51SixteenOrbits Green51TenDimensions
open Green51SmallCodeProfiles Green51SixteenSites
namespace Green51SmallOrbitTypes
local notation "F" => ZMod 2
local notation "V" => Cube 11

def Profile (n : ℕ) (A : Finset V) (i : Fin 5) : Prop :=
  ∃a : Fin n ↪ V, univ.image a=A ∧ Green51SparseWordTypes.Signature (Green51SimplexSection.augmented a).ker
    (Green51SmallCodeProfiles.rank n i) (weight i) (excess n i)

theorem presentation {n : ℕ} (length : n=13 ∨ n=14) {A : Finset V} (size : A.card=n) (avoid : ¬∃p,FlatAt A p) :
    ∃i : Fin 5,Profile n A i := by
  classical
  subst n
  have len := length
  have free (T : Finset V) (sub : T⊆A) (sz : T.card=4 ∨ T.card=6) : (∑x∈T,x)≠0 :=
    fun z => avoid ((Green51AffineRankTest.affine_iff A (by omega)).mpr (Or.inl ⟨T,sub,sz,z⟩))
  obtain ⟨P,eval,parity,kernel,_⟩ := Green51SparseDimensions.even_pair_columns A free
  have dist (c : P.ker) (nz : c≠0) : 8≤(supp c.val).card := by
    have e := parity c.val c.property
    by_contra! small
    exact nz (Subtype.ext (kernel c.val (by omega) c.property))
  have lower : A.card-12≤Module.finrank F P.ker := by
    have h := P.finrank_range_add_finrank_ker
    have b := Submodule.finrank_le P.range
    rw [show Module.finrank F (F×V)=12 by simp [Cube,Module.finrank_prod]] at b
    rw [show Module.finrank F (Cube A.card)=A.card by simp [Cube]] at h
    omega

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
  have words (x:P.ker) (nz : x≠0) : (supp x.val).card∈({8,10,12,14}:Finset ℕ) := by
    have cap : (supp x.val).card≤A.card := (supp x.val).card_le_univ.trans_eq (by simp)
    have low := dist x nz
    have ev := parity x.val x.property
    simp only [mem_insert,mem_singleton]
    omega
  obtain ⟨i,hi⟩ := spectrum len P.ker lower words
  refine ⟨i,a,?_,?_⟩
  · ext x
    constructor
    · rintro h
      obtain ⟨j,_,rfl⟩ := mem_image.mp h
      exact (A.equivFin.symm j).property
    · intro hx
      exact mem_image.mpr ⟨A.equivFin ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (A.equivFin.symm_apply_apply _)⟩
  · rw [pa];exact hi

theorem same_type {n : ℕ} (length : n=13 ∨ n=14) {A B : Finset V} {i : Fin 5}
    (ha : Profile n A i) (hb : Profile n B i) : AffineCopy A B := by
  obtain ⟨a,ai,ac⟩ := ha
  obtain ⟨b,bi,bc⟩ := hb
  have nonzero : weight i≠0 := by fin_cases i <;> decide
  have small : excess n i≤2 := by rcases length with rfl|rfl <;> fin_cases i <;> decide
  have iso := Green51SparseWordTypes.same_signature nonzero small ac bc
  obtain ⟨g,t,h⟩ := (Green51AffineCodeOrbits.orbit_iff ⟨0,by omega⟩ a b a.injective).mpr iso
  exact ⟨g,t,by simpa only [ai,bi] using h⟩

theorem identify {n : ℕ} (length : n=13 ∨ n=14) (row : Fin 5 → Finset V) (deg : Fin 5 → ℕ)
    (distinct : Function.Injective deg) (valid : ∀i,(row i).card=n ∧ ¬∃p,FlatAt (row i) p)
    (count : ∀i,(extensions (row i)).card=deg i) {A : Finset V} (size : A.card=n) (avoid : ¬∃p,FlatAt A p) :
    ∃i : Fin 5, AffineCopy (row i) A ∧ (extensions A).card=deg i := by
  choose code hc using (fun i => presentation length (valid i).1 (valid i).2)
  have preserve {U W : Finset V} (h : AffineCopy U W) : (extensions U).card=(extensions W).card := by
    obtain ⟨g,t,rfl⟩ := h;exact extension_count_image U g t
  have inj : Function.Injective code := by
    intro i j eq
    exact distinct ((count i).symm.trans ((preserve (same_type length (hc i) (eq.symm ▸ hc j))).trans (count j)))
  obtain ⟨k,hk⟩ := presentation length size avoid
  obtain ⟨i,rfl⟩ := Finite.surjective_of_injective inj k
  have copy := same_type length (hc i) hk
  exact ⟨i,copy,(preserve copy).symm.trans (count i)⟩

end Green51SmallOrbitTypes
#print axioms Green51SmallOrbitTypes.identify
