import HosoyaFiniteImageDeficit
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators

/-! A nonpermutation polynomial omits a positive fraction of a prime field if its degree is bounded. -/
namespace Arxiv.«2211.10788».PolynomialPrimeSupport
open Finset Polynomial
open scoped Classical
noncomputable section
variable {q : ℕ} [Fact q.Prime]

private theorem sum_eval_zero (P : (ZMod q)[X]) (lt : P.natDegree < q-1) : ∑ x,P.eval x=0 := by
  simp_rw [eval_eq_sum_range]
  rw [sum_comm]
  apply sum_eq_zero;intro j hj
  rw [←mul_sum,FiniteField.sum_pow_lt_card_sub_one (ZMod q) j,mul_zero]
  rw [ZMod.card]
  have := mem_range.mp hj
  omega

theorem value_set_gap (P : (ZMod q)[X]) (d : ℕ) (hd : 0 < d) (deg : P.natDegree≤d)
    (absent : ∃ y : ZMod q, ∀ x, P.eval x≠y) :
    q-1≤2*(q-imageSize P.eval)*d := by
  obtain ⟨y,hy⟩ := absent
  let bad := badFibres P.eval
  let f : (ZMod q)[X] := ∏ i∈bad.erase y,(X-C i)
  have zero : multiplicity P.eval y=0 := by simp [multiplicity,hy]
  have nz : f.eval y≠0 := by
    simp only [f,eval_prod,eval_sub,eval_X,eval_C,ne_eq,prod_eq_zero_iff]
    rintro ⟨x,hx,h⟩;exact (ne_of_mem_erase hx) (sub_eq_zero.mp h).symm
  have kills {z : ZMod q} (hz : z≠y) (defect : multiplicity P.eval z≠1) : f.eval z=0 := by
    simp only [f,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_erase.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,defect⟩⟩) (sub_self _)
  have size : f.natDegree≤2*(q-imageSize P.eval) := by
    have b := bad_card_le P.eval
    rw [ZMod.card] at b
    refine (natDegree_prod_le (s:=bad.erase y) (f:=fun i => X-C i)).trans ?_
    simp only [natDegree_X_sub_C,sum_const,smul_eq_mul,mul_one]
    exact (card_le_card (erase_subset ..)).trans b
  by_contra! small
  have fc := natDegree_comp_le (p:=f) (q:=P)
  have low := sum_eval_zero (f.comp P) (lt_of_le_of_lt (fc.trans (Nat.mul_le_mul size deg)) small)
  have lowf := sum_eval_zero f (lt_of_le_of_lt (size.trans (Nat.le_mul_of_pos_right _ hd)) small)
  simp only [eval_comp] at low
  rw [fibre_sum P.eval f.eval] at low
  have diff : ∑ z : ZMod q, ((multiplicity P.eval z : ZMod q)-1)*f.eval z=0 := by
    simp_rw [sub_mul,one_mul];rw [sum_sub_distrib,low,lowf,sub_zero]
  rw [sum_eq_single y] at diff
  · simp [zero] at diff
    exact nz diff
  · intro z _ hz
    by_cases h : multiplicity P.eval z=1
    · simp [h]
    · simp [kills hz h]
  · simp

#print axioms value_set_gap
end
end Arxiv.«2211.10788».PolynomialPrimeSupport
