import Erdos722PrivateQuartetSupport

/-! Recover the entire action on the projective row indices from the common points. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def mapsCover (e : Equiv.Perm K) : Prop :=
  ∀ t : OnePoint K,∃ s : OnePoint K,∀ B : Finset K,B.map e.toEmbedding∈row s ↔ B∈row t

theorem induced_row_permutation (hq : 8≤Fintype.card K) (e : Equiv.Perm K) (he : mapsCover e) :
    ∃ v : Equiv.Perm (OnePoint K),∀ t B,B.map e.toEmbedding∈row (v t) ↔ B∈row t := by
  classical
  choose v hv using he
  have inj : Function.Injective v := by
    intro a b same
    apply rows_injective hq
    ext B
    rw [←hv a B,←hv b B,same]
  exact ⟨Equiv.ofBijective v ⟨inj,Finite.surjective_of_injective inj⟩,hv⟩

theorem recover_labels (hq : 11≤Fintype.card K) (e : Equiv.Perm K) (v : Equiv.Perm (OnePoint K))
    (maps : ∀ t B,B.map e.toEmbedding∈row (v t) ↔ B∈row t) : v=extendedPoints e := by
  have back (s : OnePoint K) (B : Finset K) : B.map e.symm.toEmbedding∈row (v.symm s) ↔ B∈row s := by
    have h := maps (v.symm s) (B.map e.symm.toEmbedding)
    have undo : (B.map e.symm.toEmbedding).map e.toEmbedding = B := by
      ext x
      simp [mem_map_equiv]
    simpa only [undo,Equiv.apply_symm_apply] using h.symm
  have forward (t : OnePoint K) (x : K) : (↑x : OnePoint K)≠t ↔ (↑(e x) : OnePoint K)≠v t := by
    rw [←exclusive_support hq,←exclusive_support hq]
    constructor
    · rintro ⟨B,hB,hx⟩
      exact ⟨_,move_exclusive e v maps hB,mem_map.mpr ⟨x,hx,rfl⟩⟩
    · rintro ⟨B,hB,hx⟩
      exact ⟨B.map e.symm.toEmbedding,by simpa using move_exclusive e.symm v.symm back hB,
        mem_map.mpr ⟨e x,hx,e.symm_apply_apply x⟩⟩
  have finite (x : K) : v (↑x : OnePoint K)=(↑(e x) : OnePoint K) := by
    by_contra h
    exact ((forward (↑x) x).mpr (Ne.symm h)) rfl
  ext t
  cases t with
  | coe x => exact finite x
  | infty =>
    change v ∞=∞
    cases h : v ∞ with
    | infty => rfl
    | coe y =>
      have eq : v (↑(e.symm y) : OnePoint K)=v ∞ := by rw [finite,e.apply_symm_apply,h]
      exact (coe_ne_infty _ (v.injective eq)).elim

theorem mapsCover_iff (hq : 11≤Fintype.card K) (e : Equiv.Perm K) :
    mapsCover e ↔ ∀ t B,B.map e.toEmbedding∈row (extendedPoints e t) ↔ B∈row t := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := induced_row_permutation (by omega) e h
    rwa [←recover_labels hq e v hv]
  · exact fun h t ↦ ⟨_,h t⟩

#print axioms induced_row_permutation
#print axioms recover_labels
#print axioms mapsCover_iff
end Erdos722.FoldedSystems
