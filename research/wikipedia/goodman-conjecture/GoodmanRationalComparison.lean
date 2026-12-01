import GoodmanRationalWeights
import GoodmanQuotientRecurrence

/-! Comparison of the rational interpolation weights with the exact Goodman weights. -/
open Finset
namespace GoodmanConjecture.RationalCoefficients

private theorem factorial_ratio {p n k : ℕ} (hk : 1 ≤ k) (hkp : k ≤ p) (hkn : k ≤ n) :
    n.factorial*(k+p).factorial*(n+k) ≤ (2*k)*k.factorial*(n+p).factorial := by
  let S := (range p).erase (k-1)
  let f := fun j : ℕ => k+1+j
  let g := fun j : ℕ => n+1+j
  have le : (∏ j ∈ S, f j) ≤ ∏ j ∈ S, g j :=
    Finset.prod_le_prod' (fun _ _ => by dsimp [f,g]; omega)
  have hi : k-1 ∈ range p := mem_range.mpr (by omega)
  have fk := Finset.prod_erase_mul (range p) f hi
  have gk := Finset.prod_erase_mul (range p) g hi
  change (∏ j ∈ S, f j)*f (k-1) = _ at fk
  change (∏ j ∈ S, g j)*g (k-1) = _ at gk
  have fk' : f (k-1)=2*k := by dsimp [f]; omega
  have gk' : g (k-1)=n+k := by dsimp [g]; omega
  rw [fk'] at fk
  rw [gk'] at gk
  rw [← Nat.factorial_mul_ascFactorial k p,← Nat.factorial_mul_ascFactorial n p,
    Nat.ascFactorial_eq_prod_range,Nat.ascFactorial_eq_prod_range,← fk,← gk]
  calc
    _ = (n.factorial*k.factorial*(2*k)*(n+k))*(∏ j ∈ S, f j) := by ring
    _ ≤ (n.factorial*k.factorial*(2*k)*(n+k))*(∏ j ∈ S, g j) := Nat.mul_le_mul_left _ le
    _ = _ := by ring

noncomputable def goodmanWeight (p n k : ℕ) : ℝ :=
  (2*k*(n+p).factorial : ℝ) /
    ((p-k).factorial*(p+k).factorial*(n-p-1).factorial*((n : ℝ)^2-k^2))

theorem coefficient_comparison {p m i : ℕ} (hi : i < p) (hm : p ≤ m) :
    (m+1 : ℝ)*weight p m i ≤ (i+1 : ℝ)*goodmanWeight p (m+1) (i+1) := by
  have hc := factorial_ratio (p:=p) (n:=m+1) (k:=i+1) (by omega) (by omega) (by omega)
  rw [Nat.factorial_succ m, Nat.factorial_succ i, Nat.add_comm (i+1) p] at hc
  have hc' : ((m : ℝ)+1)*m.factorial*(p+(i+1)).factorial*((m : ℝ)+1+(i+1)) ≤
      (2*(i+1 : ℝ))*((i+1 : ℝ)*i.factorial)*(m+1+p).factorial := by exact_mod_cast hc
  have hpos : 0 < (m : ℝ)-i := sub_pos.mpr (by exact_mod_cast hi.trans_le hm)
  have hplus : 0 < (m : ℝ)+1+(i+1) := by positivity
  have den : ((m : ℝ)+1)^2-((i : ℝ)+1)^2 = ((m : ℝ)-i)*(m+1+(i+1)) := by ring
  unfold goodmanWeight weight
  rw [show p-(i+1)=p-1-i by omega,show m+1-p-1=m-p by omega]
  push_cast
  rw [den]
  rw [mul_div_assoc',mul_div_assoc']
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have pos := mul_nonneg (le_of_lt hpos) (show 0 ≤ ((m-p).factorial : ℝ)*(p-1-i).factorial by positivity)
  nlinarith only [mul_nonneg pos (sub_nonneg.mpr hc')]

theorem quotient_envelope {P Q : Polynomial ℂ} {p n : ℕ} (hp : 0 < p) (hn : p < n)
    (hP : P.natDegree ≤ p) (hQ : Q.natDegree ≤ p)
    (regular : ∀ z : ℂ, ‖z‖ < 1 → Q.eval z ≠ 0) :
    ‖coeff (fun z => P.eval z/Q.eval z) n‖ ≤
      ∑ i ∈ range p, weight p (n-1) i*‖coeff (fun z => P.eval z/Q.eval z) (i+1)‖ := by
  have b := explicit_extrapolation hp (by omega : p ≤ n-1) (rational_recurrence hP hQ regular)
  simpa [show n-1+1=n by omega] using b

#print axioms GoodmanConjecture.RationalCoefficients.coefficient_comparison
#print axioms GoodmanConjecture.RationalCoefficients.quotient_envelope
end GoodmanConjecture.RationalCoefficients
