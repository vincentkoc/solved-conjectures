# Imaginary entries in fourth-root Hadamard matrices

Let $H$ be a fourth-root Hadamard matrix of order $n\equiv2\pmod4$, with $n>2$. Write $E$ for the number of its entries equal to $i$ or $-i$, in its given coordinates. Then
$$
E=n \qquad\text{or}\qquad E\ge \min\{n+8,2(n-1)\}.
$$
In particular, every order $n\ge10$ in this congruence class excludes the seven counts immediately above $n$. At $E=n$, the imaginary entries form a permutation matrix in support. A column permutation and real row signs bring $H$ to $C+iI$, where $C$ is a real symmetric conference matrix. Conversely, every such $C$ gives equality. Thus a matrix attaining $E=n$ exists in this order exactly when a real symmetric conference matrix exists in the same order. The question of fourth-root Hadamard existence at every positive even order remains open. [Pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/ButsonHadamardMatrix.lean) · [Gap](ButsonImaginaryGap.lean) · [Equality case](ButsonConferenceNormalForm.lean)

## A binary parity constraint

Let $A_{ij}\in\mathbf F_2$ indicate an imaginary entry. For any reference row $r$, the differences $A_i+A_r$ for $i\ne r$ have even weight. Two distinct such differences have scalar product one. This follows by normalizing with the reference row and taking the real and imaginary parts of the complex orthogonality identity. It also applies to the adjoint matrix and hence to columns. [Centered phases](ButsonCenteredPhases.lean) · [Gram identity](ButsonBinaryGram.lean)

Fix any reference row $r$ and column $c$. Replace $A_{ij}$ by $A_{ij}+A_{rj}+A_{ic}+A_{rc}$. Delete $r,c$, then any further row and column of the remaining array. The resulting $(n-2)$-square binary matrix has determinant one. Its support therefore admits an odd number of perfect matchings. This conclusion includes $n=2$, with the empty matching. [Dephased support](ButsonCrossParity.lean) · [Minors and matchings](ButsonParityMatchings.lean)

When $E<2(n-1)$, every row and column has odd support degree. Each singleton row meets a singleton column. If any rows have degree greater than one, there are at least four such rows and each contributes at least two entries beyond a singleton. These facts give the gap. At equality the conference matrix has zero diagonal, off-diagonal entries in $\{-1,1\}$, and $CC^{\mathsf T}=(n-1)I$. [Sparse incidence](ButsonSparseIncidence.lean) · [Orthogonality](ButsonSparseOrthogonality.lean) · [Conference construction](ButsonConferenceLift.lean)

Liang, Hu, Sun and Chen determined all possible counts of real entries for general complex Hadamard matrices of order six. Their Theorem 9 already excludes 7, 8 and 9 nonreal entries in that order. The uniform bound and the binary minors here use fourth-root entries. Existing formal reductions of the existence question include constructions from quaternary Legendre pairs and Paley-type arithmetic conditions. [Order-six classification](https://arxiv.org/abs/1904.10181) · [Legendre pairs](https://github.com/lefttosolve2/open-math-agents/pull/124990) · [Paley reduction](https://github.com/lefttosolve2/open-math-agents/pull/128163)

## Kernel replay

Independent elaboration and kernel replay at the pinned host checked thirteen modules and reproduced fifteen object parts. The twenty embedded reports, all seventy-nine inventoried declarations (including seventeen private declarations), and the six reports in the comparison below used only the standard axioms.

```lean
import ButsonConferenceNormalForm
import ButsonParityMatchings

/-! Compare the imaginary-entry gap and parity obstructions with the original fourth-root matrices. -/

set_option pp.fullNames true

open Finset Matrix Complex ButsonHadamardMatrix

example {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) : IsButsonHadamard 4 M ↔
    0<(4:ℕ) ∧ (∀ i j, M i j^4=1) ∧ M*M.conjTranspose=(n:ℂ) • 1 := Iff.rfl

#check (@ButsonHadamardMatrix.butson_hadamard_fourth_roots_conjecture :
  ∀ m : ℕ, 1 ≤ m → ∃ M : Matrix (Fin (2*m)) (Fin (2*m)) ℂ, IsButsonHadamard 4 M)

example {n b : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hm : IsButsonHadamard 4 M)
    (hn : n=4*b+2) (big : 2<n) :
    let E := ∑ i, (univ.filter (fun j => (M i j).im≠0)).card
    E=n ∨ min (n+8) (2*(n-1))≤E := ImaginarySupport.imaginary_gap hm hn big

example {n b : ℕ} (hn : n=4*b+2) (big : 2<n) :
    (∃ M : Matrix (Fin n) (Fin n) ℂ, IsButsonHadamard 4 M ∧
      (∑ i, (univ.filter (fun j => (M i j).im≠0)).card)=n) ↔
    ∃ C : Matrix (Fin n) (Fin n) ℝ, (∀ i, C i i=0) ∧ (∀ i j, i≠j → C i j=1 ∨ C i j= -1) ∧
      C.transpose=C ∧ C*C.transpose=((n:ℝ)-1) • 1 := ImaginarySupport.attainable_iff_conference hn big

example {b : ℕ} {M : Matrix (Fin (4*b+2)) (Fin (4*b+2)) ℂ} (hm : IsButsonHadamard 4 M)
    (r c : Fin (4*b+2)) (s d : Fin (4*b+1)) :
    Odd (ImaginarySupport.matchings (ImaginarySupport.crossMinor M r c s d)).card :=
  ImaginarySupport.odd_matchings hm r c s d

#print axioms ButsonHadamardMatrix.ImaginarySupport.binary_gram
#print axioms ButsonHadamardMatrix.ImaginarySupport.all_minors
#print axioms ButsonHadamardMatrix.ImaginarySupport.odd_matchings
#print axioms ButsonHadamardMatrix.ImaginarySupport.imaginary_gap
#print axioms ButsonHadamardMatrix.ImaginarySupport.conference_normal_form
#print axioms ButsonHadamardMatrix.ImaginarySupport.attainable_iff_conference
```
