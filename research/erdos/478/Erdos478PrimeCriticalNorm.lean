import Erdos478PrimeAuxiliarySlopes
import Erdos478PrimeBinomialRootTransport

/-! The critical binomial gives one explicit derivative norm for the
factorial gap at every prime dividing the length minus one. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

theorem strip_auxiliary_factors {K : Type*} [Field K] {q m : ℕ} [Fact q.Prime] [CharP K q]
    {f : K[X]} (sf : f.Splits) (mf : f.Monic) (odd : Odd f.natDegree)
    (sg : (auxiliaryCore K q).Splits) (form : f = X*(auxiliaryCore K q)^(m+1)-1) :
    (f.roots.map f.derivative.eval).prod =
      (f.roots.map (fun a => a^(q-1)-((m:K)+2))).prod := by
  have slopes (a : K) : f.derivative.eval a =
      (auxiliaryCore K q).eval a ^ m * a * (a^(q-1)-((m:K)+2)) := by
    rw [form,auxiliary_first_slopes]
    simp
  have lin : (f.roots.map (fun a => a)).prod=1 := by
    simpa using odd_linear_root_product sf mf odd (z:=0) (by rw [form]; simp)
  simp only [slopes,Multiset.prod_map_mul,Multiset.prod_map_pow,
    auxiliary_core_root_product sf mf odd sg form,lin,one_pow,one_mul]

theorem first_characteristic_norm {K : Type*} [Field K] {q m : ℕ} [hp : Fact q.Prime] [CharP K q]
    {f : K[X]} (sf : f.Splits) (mf : f.Monic) (odd : Odd f.natDegree)
    (sg : (auxiliaryCore K q).Splits)
    (sb : (X^(q-1)-C ((m:K)+2)).Splits)
    (form : f=X*(auxiliaryCore K q)^(m+1)-1)
    (even : Even (q-1)) (cop : (q-1).Coprime (m+2))
    (nonzero : (m:K)+1≠0) (regular : (m:K)+2≠0) :
    (f.roots.map f.derivative.eval).prod=1-((m:K)+2)^(m+2) := by
  let B : K[X] := X^(q-1)-C ((m:K)+2)
  have pos : 0<q-1 := by have := hp.out.one_lt; omega
  have dim : B.natDegree=q-1 := natDegree_X_pow_sub_C
  have nz : B≠0 := by intro zero; rw [zero,natDegree_zero] at dim; omega
  have monic : B.Monic := monic_X_pow_sub_C _ pos.ne'
  have cast : ((q-1:ℕ):K)=-1 := by
    rw [Nat.cast_sub hp.out.one_le,CharP.cast_eq_zero K q,Nat.cast_one,zero_sub]
  have powq : ((m:K)+1)^q=(m:K)+1 := by
    change (frobenius K q) ((m:K)+1) = _
    rw [map_add,map_natCast,map_one]
  have powd : ((m:K)+1)^(q-1)=1 := by
    apply mul_right_cancel₀ nonzero
    rw [←pow_succ,Nat.sub_add_cancel hp.out.pos,one_mul,powq]
  have norm : (((m:K)+1)^(m+1))^(q-1)=1 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul,powd,one_pow]
  have val {x : K} (hx : x∈B.roots) :
      f.eval x=((m:K)+1)^(m+1)*x^(m+2)-1 := by
    have xpow : x^(q-1)=(m:K)+2 := by simpa [B,IsRoot.def,sub_eq_zero] using (mem_roots nz).mp hx
    have core : (auxiliaryCore K q).eval x=((m:K)+1)*x := by
      simp only [auxiliaryCore,eval_sub,eval_pow,eval_X]
      rw [show x^q=x^(q-1)*x by rw [←pow_succ,Nat.sub_add_cancel hp.out.pos],xpow]
      ring
    rw [form]
    simp only [eval_sub,eval_mul,eval_X,eval_pow,core,eval_one,mul_pow,pow_succ x (m+1)]
    ring
  have evaluations : B.roots.map f.eval=B.roots.map (fun x : K => ((m:K)+1)^(m+1)*x^(m+2)-1) :=
    Multiset.map_congr rfl (fun x hx => val hx)
  have h := monic_root_products_swap sf mf sb monic
  have sign : (-1:K)^(f.natDegree*B.natDegree)=1 := by rw [dim,mul_comm,pow_mul,even.neg_one_pow,one_pow]
  change (f.roots.map B.eval).prod=(-1)^(f.natDegree*B.natDegree)*(B.roots.map f.eval).prod at h
  rw [sign,one_mul,evaluations,even_binomial_norm pos even (by rw [cast]; exact neg_ne_zero.mpr one_ne_zero)
    regular norm cop sb] at h
  rw [strip_auxiliary_factors sf mf odd sg form]
  simpa only [B,eval_sub,eval_pow,eval_X,eval_C] using h

#print axioms strip_auxiliary_factors
#print axioms first_characteristic_norm
end
end Erdos478.PrimeLengthSieve
