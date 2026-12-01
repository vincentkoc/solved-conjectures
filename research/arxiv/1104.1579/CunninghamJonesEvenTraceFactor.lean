import CunninghamJonesEvenTraceCircle
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A small trace of a monic integral factor must vanish exactly. -/
namespace CunninghamChain.JonesEvenTrace
open Finset Polynomial
open scoped Classical
noncomputable section
variable {I J : Type*} [Fintype I] [Fintype J]

theorem integral_trace (A H : ℤ[X]) (a : I → ℂ)
    (fac : H.map (Int.castRingHom ℂ)=rootPolynomial a) :
    ∃ t : ℤ, (t:ℂ)=∑ i,atValue A (a i) := by
  refine ⟨totalValue (I:=I) A H,?_⟩
  have h:=descend_map (totalForm (I:=I) A) (total_symmetric A) H (Int.castRingHom ℂ)
  change ((totalValue (I:=I) A H:ℤ):ℂ)=_
  rw [fac] at h
  exact h.trans (total_roots A a)

theorem vanishing_integer_trace {v : I → ℂ} {t : ℤ} (trace : (t:ℂ)=∑ i,v i)
    {n : ℕ} (pos : 0<n) (card : Fintype.card I ≤ n) (tiny : ∀ i, |2*(v i).re| * (n:ℝ) < 1) :
    t=0 := by
  have real_trace:=congrArg Complex.re trace
  simp only [Complex.intCast_re,Complex.re_sum] at real_trace
  have bound : (∑ i,|2*(v i).re|)*(n:ℝ) ≤ Fintype.card I := by
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum (fun i _ => (tiny i).le)).trans_eq (by simp)
  have tri:=abs_sum_le_sum_abs (fun i => 2*(v i).re) univ
  rw [←Finset.mul_sum,←real_trace,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at tri
  have le:=(mul_le_mul_of_nonneg_right tri (show (0:ℝ)≤n by positivity)).trans bound
  by_contra ne
  have ht : 1 ≤ |(t:ℝ)| := by exact_mod_cast Int.one_le_abs ne
  have hn : (0:ℝ)<n := by exact_mod_cast pos
  have hc : (Fintype.card I:ℝ) ≤ n := by exact_mod_cast card
  nlinarith [mul_le_mul_of_nonneg_right ht hn.le]

theorem rootPolynomial_join {R : Type*} [CommRing R] (a : I → R) (b : J → R) :
    rootPolynomial (Sum.elim a b)=rootPolynomial a*rootPolynomial b := by
  classical
  simp [rootPolynomial,Fintype.prod_sum_type]

theorem obstruction_zero (A : ℤ[X]) (s : Finset I) (a : I → ℂ)
    (h : ∑ i ∈ s, atValue A (a i)=0) : obstruction A s (rootPolynomial a)=0 := by
  rw [obstruction_roots]
  exact prod_eq_zero (mem_powersetCard.mpr ⟨subset_univ s,rfl⟩) h

theorem partial_sum_zero (A H : ℤ[X]) (a : I → ℂ) (b : J → ℂ)
    (fac : H.map (Int.castRingHom ℂ)=rootPolynomial a)
    {n : ℕ} (pos : 0<n) (card : Fintype.card I ≤ n)
    (tiny : ∀ i, |2*(atValue A (a i)).re| * (n:ℝ) < 1) :
    obstruction A (univ.map (Function.Embedding.inl : I ↪ I ⊕ J))
      (rootPolynomial (Sum.elim a b))=0 := by
  obtain ⟨t,h⟩:=integral_trace A H a fac
  have ht:=vanishing_integer_trace h pos card tiny
  rw [ht,Int.cast_zero] at h
  apply obstruction_zero
  simpa using h.symm

#print axioms partial_sum_zero
end
end CunninghamChain.JonesEvenTrace
