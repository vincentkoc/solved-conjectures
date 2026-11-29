import Erdos478ModulusCollisionSieve

/-! # Recovering factorial indices and identifying noninjective residue classes -/
namespace Erdos478.ModularDecoding
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Return the least index giving the requested observation; absent observations return zero. -/
def recover (I : Finset ℕ) (f : ℕ → V) (v : V) : ℕ :=
  if h : (I.filter (fun x => f x=v)).Nonempty then (I.filter (fun x => f x=v)).min' h else 0

theorem recover_spec {I : Finset ℕ} {f : ℕ → V} {v : V} (hv : v∈I.image f) :
    recover I f v∈I ∧ f (recover I f v)=v := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have full : (I.filter (fun n => f n=f x)).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [recover,dif_pos full]
  exact mem_filter.mp (min'_mem _ full)

theorem count_recovered (I : Finset ℕ) (f : ℕ → V) :
    (I.filter (fun x => recover I f (f x)=x)).card=(I.image f).card := by
  let G := I.filter (fun x => recover I f (f x)=x)
  have eq : G.image f=I.image f := by
    apply Subset.antisymm (image_subset_image (filter_subset ..))
    intro v hv
    obtain ⟨hi,back⟩ := recover_spec hv
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨hi,by rw [back]⟩,back⟩
  have inj : Set.InjOn f (G:Set ℕ) := fun x hx y hy e =>
    (mem_filter.mp hx).2.symm.trans ((congrArg (recover I f) e).trans (mem_filter.mp hy).2)
  exact (card_image_of_injOn inj).symm.trans (congrArg card eq)

def ambiguousClasses (I : Finset ℕ) (f : ℕ → V) (m : ℕ) :=
  (repeats I (tagged f m)).image fun e => e.1%m

theorem mem_ambiguous {I : Finset ℕ} {f : ℕ → V} {m a : ℕ} :
    a∈ambiguousClasses I f m ↔ ¬Set.InjOn f (↑(I.filter fun x => x%m=a) : Set ℕ) := by
  constructor
  · intro ha inj
    obtain ⟨⟨i,j⟩,h,eq⟩ := mem_image.mp ha
    obtain ⟨mem,lt,tag⟩ := mem_filter.mp h
    obtain ⟨hi,hj⟩ := mem_product.mp mem
    have e₁ : f i=f j := congrArg Prod.fst tag
    have e₂ : i%m=j%m := congrArg Prod.snd tag
    exact lt.ne (inj (mem_filter.mpr ⟨hi,eq⟩) (mem_filter.mpr ⟨hj,e₂.symm.trans eq⟩) e₁)
  · intro h
    by_contra miss
    apply h
    intro i hi j hj eq
    obtain ⟨hI,im⟩ := mem_filter.mp hi
    obtain ⟨hJ,jm⟩ := mem_filter.mp hj
    have t : tagged f m i=tagged f m j := Prod.ext eq (im.trans jm.symm)
    rcases lt_trichotomy i j with lt | e | gt
    · exact False.elim (miss (mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨hI,hJ⟩,lt,t⟩,im⟩))
    · exact e
    · exact False.elim (miss (mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_product.mpr ⟨hJ,hI⟩,gt,t.symm⟩,jm⟩))

#print axioms count_recovered
#print axioms mem_ambiguous
end
end Erdos478.ModularDecoding
