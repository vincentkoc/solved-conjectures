import Green51AffineProjectionGroups
import Green51DifferenceCosets
import Green51GraphDirectionInputs

/-! # Restricting graph difference targets to projected affine directions -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings
namespace Green51RectangularGraphFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

theorem sum_row {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (f : Cube x→Cube y) (v : Cube n) :
    v∈sample e.toEquiv f+sample e.toEquiv f ↔ ∃ i, f i+f (i+(e v).1)=(e v).2 := by
  constructor
  · intro hv
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    exact ⟨i,by simp [←add_assoc,ZModModule.add_self]⟩
  · rintro ⟨i,hi⟩
    let j := i+(e v).1
    have h₁ : e.symm (i,f i)∈sample e.toEquiv f := mem_image.mpr ⟨i,mem_univ _,rfl⟩
    have h₂ : e.symm (j,f j)∈sample e.toEquiv f := mem_image.mpr ⟨j,mem_univ _,rfl⟩
    have eq : e.symm (i,f i)+e.symm (j,f j)=v := by
      apply e.injective
      apply Prod.ext
      · simp [j,←add_assoc,ZModModule.add_self]
      · simpa [j] using hi
    exact eq ▸ add_mem_add h₁ h₂

noncomputable def local_targets {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (H : Submodule F (Cube x))
    (U : Finset (Cube n)) : Finset (H×Cube y) :=
  univ.filter fun z => z.1≠0 ∧ e.symm (z.1.val,z.2)∈U

private def ambient_target {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (H : Submodule F (Cube x)) :
    H×Cube y ↪ Cube n := ⟨fun z => e.symm (z.1.val,z.2),fun p q eq => by
      have h := e.symm.injective eq
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun v : Cube x×Cube y => v.2) h)⟩

theorem mapped_targets {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (H : Submodule F (Cube x))
    (U : Finset (Cube n)) (inside : ∀ z∈U, (e z).1∈H) :
    (local_targets e H U).map (ambient_target e H)=U.filter fun z => (e z).1≠0 := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨w,a⟩,hit,rfl⟩ := mem_map.mp h
    obtain ⟨non,member⟩ := (mem_filter.mp hit).2
    exact mem_filter.mpr ⟨member,by change (e (e.symm (w.val,a))).1≠0
                                    simpa using non⟩
  · intro h
    obtain ⟨hU,non⟩ := mem_filter.mp h
    let w : H := ⟨(e z).1,inside z hU⟩
    refine mem_map.mpr ⟨(w,(e z).2),mem_filter.mpr ⟨mem_univ _,?_,?_⟩,?_⟩
    · exact fun h => non (congrArg Subtype.val h)
    · simpa [w] using hU
    · change e.symm ((e z).1,(e z).2)=z
      simp

theorem local_count {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (H : Submodule F (Cube x)) (U : Finset (Cube n))
    (inside : ∀ z∈U, (e z).1∈H) :
    (local_targets e H U).card≤U.card := by
  have eq := congrArg Finset.card (mapped_targets e H U inside)
  rw [card_map] at eq
  exact eq.le.trans (card_filter_le ..)

theorem vertical_loss {n x y : ℕ} (e : Cube n ≃+ Cube x×Cube y) (H : Submodule F (Cube x)) (U : Finset (Cube n))
    (inside : ∀ z∈U, (e z).1∈H) (f : Cube x→Cube y) (hit : U⊆sample e.toEquiv f+sample e.toEquiv f) :
    U.card≤(local_targets e H U).card+1 := by
  classical
  let V := U.filter fun z => (e z).1=0
  have small : V⊆{0} := by
    intro z hz
    obtain ⟨hU,hz⟩ := mem_filter.mp hz
    obtain ⟨i,h⟩ := (sum_row e f z).mp (hit hU)
    rw [mem_singleton]
    apply e.injective
    apply Prod.ext
    · simpa using hz
    · simpa [hz,ZModModule.add_self] using h.symm
  have cardV := (card_le_card small).trans_eq (card_singleton _)
  have eq := congrArg Finset.card (mapped_targets e H U inside)
  rw [card_map] at eq
  have part := card_filter_add_card_filter_not (s:=U) (p:=fun z => (e z).1=0)
  change (U.filter fun z => (e z).1=0).card≤1 at cardV
  have align : (U.filter fun z => ¬(e z).1=0)=(U.filter fun z => (e z).1≠0) := by ext;simp
  rw [align] at part
  omega

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.sum_row
#print axioms Green51RectangularGraphFlats.local_targets
#print axioms Green51RectangularGraphFlats.mapped_targets
#print axioms Green51RectangularGraphFlats.local_count
#print axioms Green51RectangularGraphFlats.vertical_loss
