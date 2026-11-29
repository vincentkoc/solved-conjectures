import Mathlib

/-! # Coordinate compression of symmetric-difference sumsets

Cambie, Girão and Kang, Lemma 2.1, use coordinate compression to control the
VC dimension of iterated symmetric differences. Here we record set containment
for a pair of families before taking its VC dimension.
-/

open Finset
open scoped FinsetFamily symmDiff

namespace Green51Shattering
variable {ι : Type*} [DecidableEq ι]

def sums (A B : Finset (Finset ι)) : Finset (Finset ι) :=
  (A ×ˢ B).image fun p => p.1 ∆ p.2

theorem sum_mem {A B : Finset (Finset ι)} {x y : Finset ι} (hx : x ∈ A) (hy : y ∈ B) :
    x ∆ y ∈ sums A B := mem_image.mpr ⟨(x,y), mem_product.mpr ⟨hx,hy⟩, rfl⟩

private theorem toggle_of_mem {x : Finset ι} {a : ι} (ha : a ∈ x) :
    x ∆ {a} = x.erase a := by
  ext i; simp only [mem_symmDiff, mem_singleton, mem_erase]; grind

private theorem toggle_of_notMem {x : Finset ι} {a : ι} (ha : a ∉ x) :
    x ∆ {a} = insert a x := by
  ext i; simp only [mem_symmDiff, mem_singleton, mem_insert]; grind

theorem compressed_fiber (a : ι) (x : Finset ι) (A : Finset (Finset ι)) :
    x ∈ 𝓓 a A ↔ if a ∈ x then x ∈ A ∧ x ∆ {a} ∈ A else x ∈ A ∨ x ∆ {a} ∈ A := by
  rw [Down.mem_compression]
  by_cases h : a ∈ x
  · simp [h, toggle_of_mem h, insert_eq_of_mem h]
  · simp [h, toggle_of_notMem h]; tauto

/-- Compressing each summand can only shrink the compressed sumset. -/
theorem sums_compress (a : ι) (A B : Finset (Finset ι)) :
    sums (𝓓 a A) (𝓓 a B) ⊆ 𝓓 a (sums A B) := by
  rintro s hs
  obtain ⟨⟨x,y⟩, mem, rfl⟩ := mem_image.mp hs
  obtain ⟨hx,hy⟩ := mem_product.mp mem
  change x ∈ 𝓓 a A at hx
  change y ∈ 𝓓 a B at hy
  change x ∆ y ∈ 𝓓 a (sums A B)
  rw [compressed_fiber] at hx hy ⊢
  have xo : x ∆ {a} ∈ A → y ∈ B → x ∆ y ∆ {a} ∈ sums A B := by
    intro h k
    rw [symmDiff_right_comm]
    exact sum_mem h k
  have yo : x ∈ A → y ∆ {a} ∈ B → x ∆ y ∆ {a} ∈ sums A B := by
    intro h k
    rw [symmDiff_assoc]
    exact sum_mem h k
  have both : x ∆ {a} ∈ A → y ∆ {a} ∈ B → x ∆ y ∈ sums A B := by
    intro h k
    have z := sum_mem h k
    rwa [symmDiff_symmDiff_symmDiff_comm, symmDiff_self, symmDiff_bot] at z
  have none : x ∈ A → y ∈ B → x ∆ y ∈ sums A B := sum_mem
  by_cases xa : a ∈ x <;> by_cases ya : a ∈ y <;>
    simp [xa, ya, Finset.mem_symmDiff] at hx hy ⊢
  · exact Or.inl (none hx.1 hy.1)
  · rcases hy with h|h
    · exact ⟨none hx.1 h, xo hx.2 h⟩
    · exact ⟨both hx.2 h, yo hx.1 h⟩
  · rcases hx with h|h
    · exact ⟨none h hy.1, yo h hy.2⟩
    · exact ⟨both h hy.2, xo h hy.1⟩
  · rcases hx with h|h <;> rcases hy with k|k
    · exact Or.inl (none h k)
    · exact Or.inr (yo h k)
    · exact Or.inr (xo h k)
    · exact Or.inl (both h k)

end Green51Shattering

#print axioms Green51Shattering.sums
#print axioms Green51Shattering.sum_mem
#print axioms Green51Shattering.compressed_fiber
#print axioms Green51Shattering.sums_compress
