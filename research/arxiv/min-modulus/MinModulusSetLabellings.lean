import MinModulusIndexedProfiles
import Mathlib.Data.Fintype.Perm

/-! # Each set has the same number of injective labellings -/

open Finset Function
namespace Arxiv.«2607.08366».RandomValidity

def supportSet {n p : ℕ} (x : Fin n → ZMod p) := univ.image x

noncomputable def labels {p : ℕ} [NeZero p] (n : ℕ) (A : Finset (ZMod p)) := by
  classical
  exact (univ : Finset (Fin n → ZMod p)).filter fun x => Injective x ∧ supportSet x=A

theorem label_count {n p : ℕ} [NeZero p] {A : Finset (ZMod p)} (hc : A.card=n) :
    (labels n A).card=n.factorial := by
  classical
  let forget (e : Fin n ≃ A) (i : Fin n) := (e i).val
  have hforget : Injective forget := by
    intro e f h
    ext i
    exact congrFun h i
  have eq : labels n A=univ.image forget := by
    ext x
    constructor
    · intro h
      obtain ⟨hinj,himg⟩ := (mem_filter.mp h).2
      have memA (i : Fin n) : x i ∈ A := himg ▸ mem_image.mpr ⟨i,mem_univ _,rfl⟩
      let f : Fin n → A := fun i => ⟨x i,memA i⟩
      have bij : Bijective f := by
        refine ⟨fun a b e => hinj (congrArg Subtype.val e),?_⟩
        rintro ⟨a,ha⟩
        have hmem : a ∈ supportSet x := himg.symm ▸ ha
        obtain ⟨i,_,hi⟩ := mem_image.mp hmem
        exact ⟨i,Subtype.ext hi⟩
      exact mem_image.mpr ⟨Equiv.ofBijective f bij,mem_univ _,rfl⟩
    · rintro h
      obtain ⟨e,_,rfl⟩ := mem_image.mp h
      refine mem_filter.mpr ⟨mem_univ _,Subtype.val_injective.comp e.injective,?_⟩
      ext a
      constructor
      · intro ha
        obtain ⟨i,_,rfl⟩ := mem_image.mp ha
        exact (e i).prop
      · intro ha
        exact mem_image.mpr ⟨e.symm ⟨a,ha⟩,mem_univ _,by simp [forget]⟩
  have f : Fin n ≃ A := Fintype.equivOfCardEq (by simpa using hc.symm)
  rw [eq,card_image_of_injective _ hforget,card_univ,Fintype.card_equiv f]
  simp

noncomputable def labelled {p : ℕ} [NeZero p] (n : ℕ) (S : Finset (Finset (ZMod p))) :=
  S.biUnion (labels n)

theorem labelled_count {p n : ℕ} [NeZero p] (S : Finset (Finset (ZMod p))) (h : ∀ A ∈ S, A.card=n) :
    (labelled n S).card=S.card*n.factorial := by
  classical
  unfold labelled
  rw [card_biUnion (by
    intro A hA B hB hne
    apply disjoint_left.mpr
    intro x hx hy
    exact hne ((mem_filter.mp hx).2.2.symm.trans (mem_filter.mp hy).2.2))]
  rw [sum_congr rfl (g:=fun _ => n.factorial) (fun A hA => label_count (h A hA))]
  simp

end Arxiv.«2607.08366».RandomValidity

#print axioms Arxiv.«2607.08366».RandomValidity.label_count
#print axioms Arxiv.«2607.08366».RandomValidity.labelled_count
