import Green17TranslatedPolynomials

/-! # Opposite-sign evaluation and complementary degree parities -/

namespace Green17ParityComponents

open Finset MvPolynomial

variable {ι : Type*}

def parity (d : ℕ) : Bool := decide (Even d)

def sign (e : Bool) : ZMod 3 := if e then 1 else -1

def degree (s : ι →₀ ℕ) : ℕ := s.sum fun _ k => k

noncomputable def part (p : MvPolynomial ι (ZMod 3)) (e : Bool) :=
  ∑ s ∈ p.support.filter (fun s => parity (degree s)=e), monomial s (coeff s p)

theorem split (p : MvPolynomial ι (ZMod 3)) (e : Bool) : part p e+part p (!e)=p := by
  classical
  conv_rhs => rw [p.as_sum]
  simp only [part,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  cases e <;> cases parity (degree s) <;> simp

theorem degree_le (p : MvPolynomial ι (ZMod 3)) (e : Bool) : (part p e).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro s hs
  exact (totalDegree_monomial_le ..).trans (le_totalDegree (mem_filter.mp hs).1)

theorem other_degree {p : MvPolynomial ι (ZMod 3)} {d : ℕ} (hd : p.totalDegree ≤ d) :
    (part p (!(parity d))).totalDegree ≤ d-1 := by
  apply totalDegree_finsetSum_le
  intro s hs
  obtain ⟨hmem,hpar⟩ := mem_filter.mp hs
  have hh : degree s ≤ d := (le_totalDegree hmem).trans hd
  have hne : degree s ≠ d := by
    intro he
    rw [he] at hpar
    cases hp : parity d <;> simp [hp] at hpar
  exact (totalDegree_monomial_le ..).trans (show degree s ≤ d-1 by omega)

theorem monomial_neg (v : ι → ZMod 3) (s : ι →₀ ℕ) (a : ZMod 3) :
    eval (-v) (monomial s a)=sign (parity (degree s))*eval v (monomial s a) := by
  classical
  simp only [eval_monomial,Pi.neg_apply,Finsupp.prod]
  have terms (i : ι) : (-v i)^s i=(-1:ZMod 3)^s i*(v i)^s i := by rw [←mul_pow,neg_one_mul]
  simp only [terms,prod_mul_distrib,prod_pow_eq_pow_sum]
  have h : ((-1:ZMod 3)^degree s)=sign (parity (degree s)) := by
    simp [sign,parity,neg_one_pow_eq_ite]
  change a*((-1:ZMod 3)^degree s*_) = _
  rw [h]; ring

theorem eval_neg (p : MvPolynomial ι (ZMod 3)) (e : Bool) (v : ι → ZMod 3) :
    eval (-v) (part p e)=sign e*eval v (part p e) := by
  classical
  simp only [part,map_sum,mul_sum]
  apply sum_congr rfl
  intro s hs
  rw [monomial_neg,(mem_filter.mp hs).2]

theorem at_origin {p : MvPolynomial ι (ZMod 3)} (hp : eval 0 p=0) (e : Bool) : eval 0 (part p e)=0 := by
  have u := congrArg (eval (0 : ι → ZMod 3)) (split p e)
  simp only [map_add,hp] at u
  have v := congrArg (eval (-(0 : ι → ZMod 3))) (split p e)
  simp only [map_add,eval_neg] at v
  rw [neg_zero,hp] at v
  let a := eval (0 : ι → ZMod 3) (part p e)
  let b := eval (0 : ι → ZMod 3) (part p (!e))
  change a+b=0 at u
  change sign e*a+sign (!e)*b=0 at v
  change a=0
  have aux (x y : ZMod 3) (s : Bool) : x+y=0 → sign s*x+sign (!s)*y=0 → x=0 := by decide +revert
  exact aux a b e u v

end Green17ParityComponents

#print axioms Green17ParityComponents.parity
#print axioms Green17ParityComponents.sign
#print axioms Green17ParityComponents.degree
#print axioms Green17ParityComponents.part
#print axioms Green17ParityComponents.split
#print axioms Green17ParityComponents.degree_le
#print axioms Green17ParityComponents.other_degree
#print axioms Green17ParityComponents.monomial_neg
#print axioms Green17ParityComponents.eval_neg
#print axioms Green17ParityComponents.at_origin
