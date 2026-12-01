import PoissonPlaneCatalogCoordinates

/-! A target shear strictly decreases the second degree and preserves the bracket. -/

set_option pp.fullNames true

open Polynomial
namespace Arxiv.«math.0608009».LeadingCoordinates

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem shear_bracket (F G : K[X][X]) (c : K) (k : ℕ) :
    jacobian F (G - C (C c) * F^k) = jacobian F G := by
  simp [jacobian, derivative_mul, derivative_pow, Derivation.leibniz, Derivation.leibniz_pow,
    dx_C, smul_eq_mul, nsmul_eq_mul]
  ring

theorem reduce_once (F G : K[X][X]) (h : jacobian F G = 1)
    (hd : 0 < F.natDegree) (hj : 0 < G.natDegree) (hdiv : F.natDegree ∣ G.natDegree) :
    ∃ (c : K) (k : ℕ), (G - C (C c) * F^k).natDegree < G.natDegree ∧
      jacobian F (G - C (C c) * F^k) = 1 := by
  obtain ⟨k,hk⟩ := hdiv
  obtain ⟨D,hD⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨J,hJ⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have rel := leading_relation F G h hD hJ
  change F.natDegree = D+1 at hD
  change G.natDegree = J+1 at hJ
  rw [←hD, ←hJ, hk] at rel
  obtain ⟨c,hc⟩ := leading_shear
    (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd)) hd rel
  have cn : c ≠ 0 := by
    rintro rfl
    simp only [map_zero,zero_mul,leadingCoeff_eq_zero] at hc
    exact ne_zero_of_natDegree_gt hj hc
  refine ⟨c,k,?_,(shear_bracket F G c k).trans h⟩
  let Q := C (C c) * F^k
  have qd : Q.natDegree = G.natDegree := by
    rw [show Q = C (C c) * F^k from rfl, natDegree_C_mul (C_ne_zero.mpr cn),
      natDegree_pow,hk,Nat.mul_comm]
  have ql : Q.leadingCoeff = G.leadingCoeff := by
    simp [Q,leadingCoeff_mul,leadingCoeff_pow,hc]
  change (G-Q).natDegree < G.natDegree
  have leq := natDegree_sub_le G Q
  rw [qd,max_self] at leq
  apply lt_of_le_of_ne leq
  intro eq
  have nz : (G-Q).leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr <| ne_zero_of_natDegree_gt (eq ▸ hj)
  apply nz
  rw [leadingCoeff,eq,coeff_sub,coeff_natDegree,←qd,coeff_natDegree,ql,sub_self]

theorem positive_mate_degree {F G : K[X][X]} (h : jacobian F G = 1)
    (hf : 1 < F.natDegree) : 0 < G.natDegree := by
  by_contra! hn
  have hg := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hn)
  rw [hg, jacobian, derivative_C, dx_C, mul_zero, zero_sub] at h
  have fn : F.derivative ≠ 0 := derivative_ne_zero.mpr (by omega)
  have gn : C (G.coeff 0).derivative ≠ (0 : K[X][X]) := by
    intro hz
    simp [hz] at h
  have eq := congrArg natDegree h
  rw [natDegree_neg, natDegree_mul fn gn, natDegree_derivative, natDegree_C, natDegree_one] at eq
  omega

theorem leading_degree_obstruction {F G : K[X][X]} (h : jacobian F G = 1)
    (hf : 1 < F.natDegree) : ¬ F.natDegree.Coprime F.leadingCoeff.natDegree := by
  intro cop
  suffices bad : ∀ n (P : K[X][X]), P.natDegree = n → jacobian F P = 1 → False by
    exact bad _ G rfl h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro P hp hJ
    have dp := positive_mate_degree hJ hf
    have eq := degree_relation F P hJ (by omega) dp
    have dvd : F.natDegree ∣ P.natDegree := cop.dvd_mul_right.mp ⟨_,eq.symm⟩
    obtain ⟨c,k,lt,one⟩ := reduce_once F P hJ (by omega) dp dvd
    exact ih _ (lt.trans_le hp.le) _ rfl one

#print axioms Arxiv.«math.0608009».LeadingCoordinates.positive_mate_degree
#print axioms Arxiv.«math.0608009».LeadingCoordinates.leading_degree_obstruction

#print axioms Arxiv.«math.0608009».LeadingCoordinates.shear_bracket
#print axioms Arxiv.«math.0608009».LeadingCoordinates.reduce_once

end Arxiv.«math.0608009».LeadingCoordinates
