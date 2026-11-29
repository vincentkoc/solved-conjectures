import Green53FrameHistogramTransfer
import Green53CommonParityFlats

/-! # Joint density bounds for the singleton caps inside the common parity kernel -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical

theorem mass_any {I Ω : Type*} [Fintype I] [Fintype Ω] (A : I→Ω→Prop) :
    mass (fun x => ∃ i,A i x)≤∑ i,mass (A i) := by
  classical
  let U (i : I) := univ.filter (A i)
  have exact_union : ∀ x,x∈univ.biUnion U ↔ ∃ i,A i x := by simp [U]
  rw [mass_finset _ _ exact_union]
  simp only [mass,←sum_div,←Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast (card_biUnion_le (s:=(univ:Finset I)) (t:=U))) (by positivity)

def sparse_section {k n : ℕ} (b : Fin (k+1)→Frame n) :=
  ∑ i,(survivors b i).card≤n-(k+1)

theorem sparse_section_tail {n k : ℕ} (pos : 0<n) :
    mass (fun b : Fin (k+1)→Frame n => ¬sparse_section b) ≤
      (k+1:ℝ)*4^k*2^k*(1+1/(2:ℝ)^k)^n/2^(n/(k+1)) := by
  classical
  let s := n/(k+1)
  have inc (b : Fin (k+1)→Frame n) (bad : ¬sparse_section b) : ∃ i,s≤(survivors b i).card := by
    by_contra! thin
    apply bad
    have le := sum_le_sum (s:=(univ:Finset (Fin (k+1)))) (fun i _ =>
      show (survivors b i).card≤ s-1 by have h := thin i; omega)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_sub,Nat.mul_one] at le
    exact le.trans (Nat.sub_le_sub_right (by simpa [s,Nat.mul_comm] using Nat.div_mul_le_self n (k+1)) _)
  have first := (mass_mono inc).trans (mass_any (fun i (b : Fin (k+1)→Frame n) => s≤(survivors b i).card))
  have le := first.trans (sum_le_sum (fun i _ => chart_tail pos i s))
  simpa [s,mul_div_assoc,Nat.cast_add,Nat.cast_one,mul_assoc] using le

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.mass_any
#print axioms Green53ThreeZeroHammingWindow.sparse_section
#print axioms Green53ThreeZeroHammingWindow.sparse_section_tail
