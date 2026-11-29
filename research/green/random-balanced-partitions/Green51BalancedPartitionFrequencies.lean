import Green51UniformBalancedColourings
import Green51CommonFlatFailureLower
import Green51BalancedPartSizes

/-! # The fraction of all balanced labelled partitions that fail after erasures -/

open scoped Pointwise

open Finset Green50Downsets Green51ColouredSubbases
open scoped Classical Pointwise
namespace Green51PartitionFailure

def word_parts {n L : ℕ} (A : Finset (Cube n)) (f : A → Fin L) (i : Fin L) : Finset (Cube n) :=
  (word_cell f i).map (Function.Embedding.subtype _)

noncomputable def balanced_words {n : ℕ} (A : Finset (Cube n)) (L : ℕ) : Finset (A → Fin L) :=
  univ.filter fun g => ∀ i,(word_cell g i).card=balanced_quota A.card L i

noncomputable def balanced_failure {n : ℕ} (A : Finset (Cube n)) (L b t : ℕ) : ℝ :=
  (((balanced_words A L).filter (fun f => ¬joint (word_parts A f) b t)).card:ℝ)/(balanced_words A L).card

theorem balanced_failure_unit {n : ℕ} (A : Finset (Cube n)) (L b t : ℕ) :
    balanced_failure A L b t∈Set.Icc 0 1 := by
  unfold balanced_failure
  refine ⟨by positivity,?_⟩
  by_cases h : (balanced_words A L).card=0
  · simp [h]
  · apply (div_le_one (show 0 < ((balanced_words A L).card:ℝ) by exact_mod_cast Nat.pos_of_ne_zero h)).mpr
    exact_mod_cast card_le_card (filter_subset _ _)

theorem balanced_word_exists {n L : ℕ} (A : Finset (Cube n)) (hl : 0 < L) :
    (balanced_words A L).Nonempty := by
  classical
  let q := balanced_quota A.card L
  have eq' : Fintype.card (Σ i : Fin L,Fin (q i))=Fintype.card A := by
    simpa [q] using quota_total A.card L hl
  let e := (Fintype.equivOfCardEq eq').symm
  let f := fun x : A => (e x).1
  refine ⟨f,mem_filter.mpr ⟨mem_univ _,fun i => ?_⟩⟩
  let emb : Fin (q i) ↪ A := ⟨fun j => e.symm ⟨i,j⟩,fun _ _ h => by simpa using e.symm.injective h⟩
  have same : word_cell f i=univ.map emb := by
    ext a
    constructor
    · intro ha
      have h : (e a).1=i := (mem_filter.mp ha).2
      obtain ⟨⟨i',j⟩,he⟩ := e.symm.surjective a
      subst a
      simp at h
      subst i'
      exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    · intro ha
      obtain ⟨j,_,rfl⟩ := mem_map.mp ha
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      change (e (e.symm ⟨i,j⟩)).1=i
      rw [e.apply_symm_apply]
  rw [same,card_map,card_univ,Fintype.card_fin]

theorem balanced_failure_eq {n L : ℕ} (A : Finset (Cube n)) (f : A → Fin L)
    (ok : f∈balanced_words A L) (b t : ℕ) :
    balanced_failure A L b t=failure_fraction A (word_cell f) b t := by
  classical
  let R := fun g : A → Fin L => ¬joint (word_parts A g) b t
  have q : quota_words f=balanced_words A L := by
    ext w
    simp only [quota_words,balanced_words,mem_filter,mem_univ,true_and]
    have good := (mem_filter.mp ok).2
    constructor <;> intro h i
    · exact (h i).symm.trans (good i)
    · exact (good i).trans (h i).symm
  have cells (π : Equiv.Perm A) : (fun i => relabel_cell A π (word_cell f i))=word_parts A (f ∘ π) := by
    funext i
    simp only [relabel_cell,word_parts,shuffle_word_cell]
  calc balanced_failure A L b t = perm_fraction A (fun π => R (f ∘ π)) := by
         rw [uniform_word_fraction,q]
         unfold balanced_failure
         have eq' : (balanced_words A L).filter (fun g => ¬joint (word_parts A g) b t) =
             @Finset.filter _ R (fun x => Classical.propDecidable (R x)) (balanced_words A L) := by
           ext x
           simp [R]
         rw [eq']
       _ = failure_fraction A (word_cell f) b t := by
         unfold failure_fraction
         congr 1
         funext π
         rw [cells]

end Green51PartitionFailure

#print axioms Green51PartitionFailure.word_parts
#print axioms Green51PartitionFailure.balanced_words
#print axioms Green51PartitionFailure.balanced_failure
#print axioms Green51PartitionFailure.balanced_word_exists
#print axioms Green51PartitionFailure.balanced_failure_eq
#print axioms Green51PartitionFailure.balanced_failure_unit
