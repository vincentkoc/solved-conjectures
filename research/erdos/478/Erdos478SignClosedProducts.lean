import Erdos478ReflectedProductStability

/-! # Closing Wilson's parity sets under negation -/
namespace Erdos478.SignedProducts

open Finset
variable {K : Type*} [Field K] [DecidableEq K]

def signs (A : Finset K) := A ∪ A.image Neg.neg

theorem mem_signs {A : Finset K} {x : K} : x∈signs A ↔ x∈A ∨ -x∈A := by
  rw [signs,mem_union,mem_image]
  constructor
  · rintro (h|⟨y,hy,rfl⟩)
    · exact Or.inl h
    · exact Or.inr (by simpa using hy)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨-x,h,neg_neg x⟩

theorem Reflected.sign_closed {E O : Finset K} (h : Reflected E O) : Reflected (signs E) (signs O) where
  even_mem hx := by
    rcases mem_signs.mp hx with h₁|h₁
    · exact mem_signs.mpr (.inl (h.even_mem h₁))
    · exact mem_signs.mpr (.inr (by simpa using h.even_mem h₁))
  odd_mem hx := by
    rcases mem_signs.mp hx with h₁|h₁
    · exact mem_signs.mpr (.inl (h.odd_mem h₁))
    · exact mem_signs.mpr (.inr (by simpa using h.odd_mem h₁))

theorem signs_free {E O : Finset K} (free : ∀ x ∈ E∪O, -x ≠ x) :
    ∀ x ∈ signs E ∪ signs O, -x ≠ x := by
  intro x hx
  rcases mem_union.mp hx with h|h
  · rcases mem_signs.mp h with h|h
    · exact free x (mem_union_left _ h)
    · exact fun eq => free (-x) (mem_union_left _ h) (by simpa using eq.symm)
  · rcases mem_signs.mp h with h|h
    · exact free x (mem_union_right _ h)
    · exact fun eq => free (-x) (mem_union_right _ h) (by simpa using eq.symm)

private theorem mem_products {E O : Finset K} {z : K} :
    z∈products E O ↔ ∃ x∈E,∃ y∈O,x*y=z := by
  simp [products]
  grind

theorem products_signs (E O : Finset K) : products (signs E) (signs O)=signs (products E O) := by
  ext z
  simp only [mem_products,mem_signs]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    rcases hx with a|a <;> rcases hy with b|b
    · exact .inl ⟨x,a,y,b,rfl⟩
    · exact .inr ⟨x,a,-y,b,mul_neg ..⟩
    · exact .inr ⟨-x,a,y,b,neg_mul ..⟩
    · exact .inl ⟨-x,a,-y,b,neg_mul_neg ..⟩
  · rintro (⟨x,hx,y,hy,rfl⟩|⟨x,hx,y,hy,eq⟩)
    · exact ⟨x,.inl hx,y,.inl hy,rfl⟩
    · exact ⟨-x,.inr (by simpa using hx),y,.inl hy,by rw [neg_mul,eq,neg_neg]⟩

def saturate (s : Shape) : Shape :=
  let e := s.1.1 || s.1.2
  let o := s.2.1 || s.2.2
  ((e,e),(o,o))

theorem saturated_shape (E O : Finset K) (x : K) :
    shape (signs E) (signs O) x=saturate (shape E O x) := by
  by_cases a : x∈E <;> by_cases b : -x∈E <;> by_cases c : x∈O <;> by_cases d : -x∈O <;>
    simp [shape,saturate,mem_signs,a,b,c,d]

#print axioms Reflected.sign_closed
#print axioms products_signs
#print axioms saturated_shape
end Erdos478.SignedProducts
