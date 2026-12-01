import Erdos722ProductSumFiltration
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! A product-length certificate is an explicit sum with a bounded number
of separated field factors. Zero entries allow a larger budget. -/
namespace Erdos722.PencilDistances
open scoped BigOperators
variable {K : Type*} [Field K] (E F : Subfield K)

theorem products_to_sum {n : ℕ} {z : K} (h : ProductSum E F n z) :
    ∃ a : Fin n → E,∃ b : Fin n → F,z=∑ i,(a i:K)*(b i:K) := by
  induction h with
  | nil =>
    exact ⟨Fin.elim0,Fin.elim0,by simp⟩
  | @add n z x y _ hx hy ih =>
    obtain ⟨a,b,eq⟩ := ih
    exact ⟨Fin.cons ⟨x,hx⟩ a,Fin.cons ⟨y,hy⟩ b,by
      simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,←eq];ring⟩

theorem sum_to_products (n : ℕ) (a : Fin n → E) (b : Fin n → F) :
    ProductSum E F n (∑ i,(a i:K)*(b i:K)) := by
  induction n with
  | zero => simpa using (ProductSum.nil (E:=E) (F:=F))
  | succ n ih =>
    rw [Fin.sum_univ_succ,add_comm ((a 0:K)*(b 0:K))]
    exact (ih (a ∘ Fin.succ) (b ∘ Fin.succ)).add (a 0).property (b 0).property

theorem products_mono {m n : ℕ} {z : K} (h : ProductSum E F m z) (le : m≤n) : ProductSum E F n z := by
  induction le with
  | refl => exact h
  | step _ ih => exact ih.pad

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.products_to_sum
#print axioms Erdos722.PencilDistances.sum_to_products
#print axioms Erdos722.PencilDistances.products_mono
