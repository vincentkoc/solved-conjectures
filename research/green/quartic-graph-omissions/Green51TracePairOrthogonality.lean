import Green51DerivativeCharacters
import Green51CubicTraceCover

/-! # Binary character orthogonality on the field and its square -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticGraphs

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def additive (v : K) : ℤ := sign (Algebra.trace F K v)

theorem additive_sum (x y : K) : additive (x+y)=additive x*additive y := by
  simp [additive,map_add,sign_sum]

theorem orthogonal (a : K) : (∑ t : K,additive (a*t))=if a=0 then (Fintype.card K : ℤ) else 0 := by
  classical
  by_cases ha : a=0
  · simp [ha,additive,sign_zero]
  rw [if_neg ha]
  obtain ⟨u,hu⟩ := Algebra.trace_surjective F K 1
  apply shifted_sum_zero (u/a)
  intro x
  rw [mul_add,additive_sum,show a*(u/a)=u by field_simp]
  simp [additive,hu,sign_one]

noncomputable def charPair (freq p : K×K) : ℤ := additive (freq.1*p.1+freq.2*p.2)

theorem char_add (f p q : K×K) : charPair f (p+q)=charPair f p*charPair f q := by
  change additive (f.1*(p.1+q.1)+f.2*(p.2+q.2))=_
  rw [show f.1*(p.1+q.1)+f.2*(p.2+q.2)=(f.1*p.1+f.2*p.2)+(f.1*q.1+f.2*q.2) by ring]
  exact additive_sum _ _

theorem pair_orthogonal (p : K×K) :
    (∑ f : K×K,charPair f p)=if p=0 then (Fintype.card K : ℤ)^2 else 0 := by
  classical
  obtain ⟨x,y⟩ := p
  rw [Fintype.sum_prod_type]
  change (∑ a : K,∑ b : K,additive (a*x+b*y))=_
  simp_rw [additive_sum,mul_comm _ x,mul_comm _ y,←mul_sum,orthogonal,←sum_mul,orthogonal]
  by_cases hx : x=0 <;> by_cases hy : y=0 <;> simp [hx,hy,Prod.ext_iff,sq]

end Green51QuarticGraphs

#print axioms Green51QuarticGraphs.additive_sum
#print axioms Green51QuarticGraphs.orthogonal
#print axioms Green51QuarticGraphs.char_add
#print axioms Green51QuarticGraphs.pair_orthogonal
