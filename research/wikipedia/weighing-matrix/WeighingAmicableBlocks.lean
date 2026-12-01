import Mathlib

/-! The three blocks in the Geramita–Pullman–Wallis doubling construction. -/

set_option pp.fullNames true

open Matrix
namespace WeighingMatrix.DyadicFamilies

variable {I : Type*} [Fintype I] [DecidableEq I]

def Entries (A : Matrix I I ℤ) := ∀ i j, A i j = -1 ∨ A i j = 0 ∨ A i j = 1

def Weighs (w : ℕ) (A : Matrix I I ℤ) := Entries A ∧ A*Aᵀ=(w:ℤ) • 1

def Amicable (A H : Matrix I I ℤ) := A*Hᵀ=H*Aᵀ

def lowBlock (A : Matrix I I ℤ) := fromBlocks A 0 0 A

def middleBlock (A H : Matrix I I ℤ) := fromBlocks A H (-H) A

def topBlock (H : Matrix I I ℤ) := fromBlocks H H H (-H)

omit [Fintype I] [DecidableEq I] in
private theorem neg_entries {A : Matrix I I ℤ} (h : Entries A) : Entries (-A) := by
  intro i j
  rcases h i j with he|he|he <;> simp [he]

omit [Fintype I] [DecidableEq I] in
private theorem zero_entries : Entries (0 : Matrix I I ℤ) := by intro i j; simp

omit [Fintype I] [DecidableEq I] in
private theorem block_entries {A B C D : Matrix I I ℤ} (a : Entries A) (b : Entries B)
    (c : Entries C) (d : Entries D) : Entries (fromBlocks A B C D) := by
  rintro (i|i) (j|j)
  · exact a i j
  · exact b i j
  · exact c i j
  · exact d i j

private theorem diag_scalar (s : ℤ) :
    fromBlocks (s • (1 : Matrix I I ℤ)) 0 0 (s • (1 : Matrix I I ℤ)) =
      s • (1 : Matrix (I ⊕ I) (I ⊕ I) ℤ) := by
  simpa using (fromBlocks_smul s (1 : Matrix I I ℤ) (0 : Matrix I I ℤ) (0 : Matrix I I ℤ) (1 : Matrix I I ℤ)).symm

theorem low_block {w : ℕ} {A H : Matrix I I ℤ} (wa : Weighs w A) (pair : Amicable A H) :
    Weighs w (lowBlock A) ∧ Amicable (lowBlock A) (topBlock H) := by
  obtain ⟨entries,gram⟩ := wa
  refine ⟨⟨block_entries entries zero_entries zero_entries entries,?_⟩,?_⟩
  · simpa [lowBlock,fromBlocks_transpose,fromBlocks_multiply,gram] using diag_scalar (I:=I) (w:ℤ)
  · unfold Amicable at pair ⊢
    simp [lowBlock,topBlock,fromBlocks_transpose,fromBlocks_multiply,pair]

theorem middle_block {w v : ℕ} {A H : Matrix I I ℤ} (wa : Weighs w A) (wh : Weighs v H)
    (pair : Amicable A H) : Weighs (w+v) (middleBlock A H) ∧
      Amicable (middleBlock A H) (topBlock H) := by
  obtain ⟨ea,ga⟩ := wa
  obtain ⟨eh,gh⟩ := wh
  unfold Amicable at pair ⊢
  refine ⟨⟨block_entries ea eh (neg_entries eh) ea,?_⟩,?_⟩
  · simpa [middleBlock,fromBlocks_transpose,fromBlocks_multiply,ga,gh,pair,add_smul,add_comm] using
      diag_scalar (I:=I) ((w:ℤ)+v)
  · simp [middleBlock,topBlock,fromBlocks_transpose,fromBlocks_multiply,pair,add_comm]

theorem top_block {v : ℕ} {H : Matrix I I ℤ} (wh : Weighs v H) : Weighs (v+v) (topBlock H) := by
  obtain ⟨eh,gh⟩ := wh
  refine ⟨block_entries eh eh eh (neg_entries eh),?_⟩
  simpa [topBlock,fromBlocks_transpose,fromBlocks_multiply,gh,add_smul] using
    diag_scalar (I:=I) ((v:ℤ)+v)

#print axioms WeighingMatrix.DyadicFamilies.low_block
#print axioms WeighingMatrix.DyadicFamilies.middle_block
#print axioms WeighingMatrix.DyadicFamilies.top_block
end WeighingMatrix.DyadicFamilies
