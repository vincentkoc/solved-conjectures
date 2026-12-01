import WilfSparseFibers

/-! The number of semigroups with a prescribed small excess in Wilf's original inequality. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open AddSubmonoid

/-- A fixed multiplicity, conductor, maximal embedding dimension, and signed Wilf excess. -/
def OriginalFiber (m c z : ℕ) := {S : AddSubmonoid ℕ // IsNumericalSemigroup S ∧
  m∈S ∧ (∀ x,0 < x → x∈S → m ≤ x) ∧ conductor S=c ∧ embeddingDim S=m ∧
    embeddingDim S*sporadicCount S=conductor S+z}

theorem excess_arithmetic {m s : ℕ} (hs : s < m) (K t : ℕ) :
    m*(K+1+t)=m*K+s+1+(m-1-s+m*t) := by
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one]
  omega

theorem sparse_original {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K)
    (S : Fiber m K s t) :
    conductor S.val ≤ embeddingDim S.val*sporadicCount S.val ∧
    embeddingDim S.val*sporadicCount S.val=conductor S.val+(m-1-s+m*t) := by
  obtain ⟨_,he,hn⟩ := Fiber.spectrum hs hpos hk S
  rw [he,hn,S.property.2.2.1,excess_arithmetic hs]
  exact ⟨Nat.le_add_right _ _,rfl⟩

noncomputable def originalEquiv {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Fiber m K s t ≃ OriginalFiber m (m*K+s+1) (m-1-s+m*t) where
  toFun S := ⟨S.val,S.property.1,S.property.2.1,(Fiber.spectrum hs hpos hk S).1,
    S.property.2.2.1,(Fiber.spectrum hs hpos hk S).2.1,(sparse_original hs hpos hk S).2⟩
  invFun S := ⟨S.val,S.property.1,S.property.2.1,S.property.2.2.2.1,by
    have h := S.property.2.2.2.2.2
    rw [S.property.2.2.2.2.1,S.property.2.2.2.1,← excess_arithmetic hs K t] at h
    have hn := Nat.eq_of_mul_eq_mul_left (hpos.trans hs) h
    rw [sporadic_formula S.property.2.1 hs S.property.2.2.2.1] at hn
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem original_count {m K s t : ℕ} (hs : s < m) (hpos : 0 < s) (hk : 2*t+3 ≤ K) :
    Nat.card (OriginalFiber m (m*K+s+1) (m-1-s+m*t))=(m-2+t-1).choose t := by
  rw [← Nat.card_congr (originalEquiv hs hpos hk),Fiber.fiber_count hs hpos hk]

theorem incompatible {m c z : ℕ} (h : ¬ m∣c+z) : IsEmpty (OriginalFiber m c z) := by
  constructor
  intro S
  apply h
  refine ⟨sporadicCount S.val,?_⟩
  simpa only [S.property.2.2.2.1,S.property.2.2.2.2.1] using S.property.2.2.2.2.2.symm

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.sparse_original
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.original_count
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.incompatible

end WilfNumericalSemigroupConjecture.SparseDefect
