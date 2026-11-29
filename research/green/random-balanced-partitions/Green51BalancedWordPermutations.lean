import Green51RelabelledCellLaw

/-! # Uniform permutations and the fibres of a prescribed colouring -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51PartitionFailure
variable {X : Type*} [Fintype X] [DecidableEq X] {L : ℕ}

def word_cell (f : X → Fin L) (i : Fin L) : Finset X := univ.filter fun x => f x=i

theorem same_quota_shuffle (f g : X → Fin L)
    (size : ∀ i,(word_cell f i).card=(word_cell g i).card) :
    ∃ e : Equiv.Perm X,f ∘ e=g := by
  classical
  let a (i : Fin L) := Fintype.equivOfCardEq (α:={x // g x=i}) (β:={x // f x=i})
    (by simpa [Fintype.card_subtype,word_cell] using (size i).symm)
  exact ⟨Equiv.ofFiberEquiv a,funext (Equiv.ofFiberEquiv_map a)⟩

theorem shuffle_word_cell (f : X → Fin L) (e : Equiv.Perm X) (i : Fin L) :
    (word_cell f i).map e.symm.toEmbedding=word_cell (f ∘ e) i := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    simpa [word_cell] using hy
  · intro h
    exact mem_map.mpr ⟨e x,by simpa [word_cell] using h,e.symm_apply_apply x⟩

theorem word_fibre_count (f g : X → Fin L)
    (size : ∀ i,(word_cell f i).card=(word_cell g i).card) :
    (univ.filter (fun e : Equiv.Perm X => f ∘ e=g)).card=
    (univ.filter (fun e : Equiv.Perm X => f ∘ e=f)).card := by
  classical
  obtain ⟨u,hu⟩ := same_quota_shuffle f g size
  let m : Equiv.Perm X ↪ Equiv.Perm X := ⟨fun e => u.trans e,by
    intro e d eq'
    ext x
    have h := Equiv.congr_fun eq' (u.symm x)
    simpa using h⟩
  have img : (univ.filter (fun e : Equiv.Perm X => f ∘ e=f)).map m =
      univ.filter (fun e : Equiv.Perm X => f ∘ e=g) := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,rfl⟩ := mem_map.mp he
      obtain ⟨_,ev⟩ := mem_filter.mp hv
      apply mem_filter.mpr
      refine ⟨mem_univ _,funext fun x => ?_⟩
      exact (congrFun ev (u x)).trans (congrFun hu x)
    · intro he
      obtain ⟨_,ev⟩ := mem_filter.mp he
      refine mem_map.mpr ⟨u.symm.trans e,mem_filter.mpr ⟨mem_univ _,funext fun x => ?_⟩,?_⟩
      · simpa [Function.comp_def] using (congrFun ev (u.symm x)).trans (congrFun hu (u.symm x)).symm
      · ext x
        change e (u.symm (u x))=e x
        rw [u.symm_apply_apply]
  rw [←img,card_map]

end Green51PartitionFailure

#print axioms Green51PartitionFailure.word_cell
#print axioms Green51PartitionFailure.same_quota_shuffle
#print axioms Green51PartitionFailure.shuffle_word_cell
#print axioms Green51PartitionFailure.word_fibre_count
