import Green60CircleRootSums

/-! # From a uniform square-circle multiplicity to the literal square sumset -/

namespace Green60SquareSumsetFibres

open Finset Green60CircleRootSums
open scoped Pointwise

def ordered (A : Finset ℕ) (s : ℕ) := (A ×ˢ A).filter fun z => z.1^2+z.2^2=s

def squares (A : Finset ℕ) := A.image (fun n => n^2)

theorem ordered_cover (A : Finset ℕ) (s : ℕ) :
    (ordered A s).card≤2*(pairs A s).card := by
  let T := pairs A s
  have sub : ordered A s⊆T ∪ (T.image Prod.swap) := by
    intro z hz
    obtain ⟨h,e⟩ := mem_filter.mp hz
    obtain ⟨l,r⟩ := mem_product.mp h
    rcases le_total z.1 z.2 with a|a
    · exact mem_union_left _ (pair_mem.mpr ⟨l,r,a,e⟩)
    · apply mem_union_right
      exact mem_image.mpr ⟨z.swap,pair_mem.mpr ⟨r,l,a,by simpa [add_comm] using e⟩,rfl⟩
  calc
    _ ≤ _ := card_le_card sub
    _ ≤ T.card+(T.image Prod.swap).card := card_union_le ..
    _ ≤ 2*T.card := by have := card_image_le (f := Prod.swap) (s := T); omega

theorem count (A : Finset ℕ) :
    A.card^2 ≤ ∑ s∈squares A+squares A,2*(pairs A s).card := by
  let f := fun z : ℕ × ℕ => z.1^2+z.2^2
  have img (z : ℕ × ℕ) (hz : z∈A×ˢA) : f z∈squares A+squares A :=
    add_mem_add (mem_image_of_mem _ (mem_product.mp hz).1) (mem_image_of_mem _ (mem_product.mp hz).2)
  calc
    A.card^2 = (A×ˢA).card := by simp [sq]
    _ = ∑ s∈squares A+squares A,(ordered A s).card := card_eq_sum_card_fiberwise img
    _ ≤ _ := sum_le_sum fun s _ => ordered_cover A s

theorem sqrt_model (S : Finset ℕ) (allSquare : ∀ n∈S,IsSquare n) :
    squares (S.image Nat.sqrt)=S ∧ (S.image Nat.sqrt).card=S.card := by
  classical
  have back (n) (hn : n∈S) : (Nat.sqrt n)^2=n := by
    obtain ⟨t,eq⟩ := allSquare n hn
    simp [eq,sq]
  constructor
  · ext n
    constructor
    · intro hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
      simpa [back t ht] using ht
    · intro hn
      exact mem_image.mpr ⟨_,mem_image_of_mem _ hn,back n hn⟩
  · exact card_image_of_injOn (fun x hx y hy eq => by rw [←back x hx,←back y hy,eq])

end Green60SquareSumsetFibres

#print axioms Green60SquareSumsetFibres.count
#print axioms Green60SquareSumsetFibres.sqrt_model
