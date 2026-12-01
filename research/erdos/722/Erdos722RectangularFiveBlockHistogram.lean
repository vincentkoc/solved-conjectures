import Erdos722SeventeenPointAgreementProfile

/-! For source order sixteen, the low-agreement counts are polynomials
in the excess of target over source order. -/
namespace Erdos722.EmbeddingAgreements
open Finset OnePoint SublineEmbeddings SublinePencils
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2]

def seventeenProfile (x j : ℕ) : ℕ :=
  if j=0 then 4*x^3+124*x^2+1504*x+6272
  else if j=1 then 68*x^2+1020*x+5355
  else if j=2 then 544*x+3264
  else upperSeventeenProfile j

theorem seventeen_histogram (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (sk : Fintype.card K=16) (se : Nat.card E=4) {x : ℕ} (sl : Fintype.card L=x+16)
    {t s : OnePoint K} (ts : t≠s) (u : OnePoint K ↪ OnePoint L)
    (hu : mapsPencil E F u t ∧ mapsPencil E F u s)
    (num : Nat.card (accepted E E F F t s)=(x+17)*(x+16)*(x+15)*4) (j : ℕ) :
    neighbors E E F F u t s j=seventeenProfile x j := by
  let N := neighbors E E F F u t s
  have coeff (i : ℕ) (hi : 2 < i) : N i=upperSeventeenProfile i :=
    seventeen_large_bins E F sk se ts u hu hi
  have moment (k : ℕ) : largeMoment 16 N k=largeMoment 16 upperSeventeenProfile k := by
    unfold largeMoment
    apply sum_congr rfl
    intro i _
    rw [coeff (3+i) (by omega)]
  have h := small_agreement_equations E E F F t s u
  change (N 0+N 1+N 2+largeMoment (Fintype.card K) N 0=_) ∧
    ((N 1+2*N 2+largeMoment (Fintype.card K) N 1)*_=_) ∧
    ((2*N 2+largeMoment (Fintype.card K) N 2)*_=_) at h
  rw [sk,sl,num,moment,moment,moment] at h
  have m0 : largeMoment 16 upperSeventeenProfile 0=1429 := by decide
  have m1 : largeMoment 16 upperSeventeenProfile 1=4437 := by decide
  have m2 : largeMoment 16 upperSeventeenProfile 2=9792 := by decide
  rw [m0,m1,m2] at h
  obtain ⟨h0,h1,h2⟩ := h
  have b2 : 2*N 2+9792=17*16*(x+15)*4 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<(x+16+1)*(x+16) by positivity)
    rw [h2]
    ring
  have b1 : N 1+2*N 2+4437=17*(x+16)*(x+15)*4 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<x+16+1 by omega)
    rw [h1]
    ring
  have n2 : N 2=544*x+3264 := by omega
  have n1 : N 1=68*x^2+1020*x+5355 := by nlinarith only [b1,n2]
  have n0 : N 0=4*x^3+124*x^2+1504*x+6272 := by nlinarith only [h0,n1,n2]
  rcases j with _|j
  · exact n0
  rcases j with _|j
  · exact n1
  rcases j with _|j
  · exact n2
  · exact coeff _ (by omega)

#print axioms seventeenProfile
#print axioms seventeen_histogram
end Erdos722.EmbeddingAgreements
