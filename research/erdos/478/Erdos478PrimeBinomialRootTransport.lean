import Erdos478TernarySlopeProducts

/-! Power maps of coprime degree transport an entire binomial root fibre.
The multiplier may be any root of unity of the same order. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section

theorem coprime_binomial_image {K : Type*} [Field K] {b c : K} {d e : ℕ}
    (hd : 0<d) (char : (d:K)≠0) (hb : b≠0) (hc : c^d=1)
    (cop : d.Coprime e) (split : (X^d-C b).Splits) :
    ((X^d-C b).roots.map (fun x : K => c*x^e))=(X^d-C (b^e)).roots := by
  classical
  let P : K[X] := X^d-C b
  let Q : K[X] := X^d-C (b^e)
  have dp : P.natDegree=d := natDegree_X_pow_sub_C
  have dq : Q.natDegree=d := natDegree_X_pow_sub_C
  have nzP : P≠0 := by intro eq; rw [eq,natDegree_zero] at dp; omega
  have nzQ : Q≠0 := by intro eq; rw [eq,natDegree_zero] at dq; omega
  have hr {x : K} (hx : x∈P.roots) : x^d=b := by
    simpa [P,IsRoot.def,sub_eq_zero] using (mem_roots nzP).mp hx
  have hc0 : c≠0 := by intro eq; simp [eq,hd.ne'] at hc
  have inj (x : K) (hx : x∈P.roots) (y : K) (hy : y∈P.roots)
      (eq : c*x^e=c*y^e) : x=y := by
    have yd := hr hy
    have yn : y≠0 := by intro zero; rw [zero,zero_pow hd.ne'] at yd; exact hb yd.symm
    have a : (x/y)^d=1 := by rw [div_pow,hr hx,yd,div_self hb]
    have eq' := mul_left_cancel₀ hc0 eq
    have v : (x/y)^e=1 := by rw [div_pow,eq',div_self (pow_ne_zero _ yn)]
    have div := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one a) (orderOf_dvd_of_pow_eq_one v)
    rw [cop.gcd_eq_one,Nat.dvd_one] at div
    have one := pow_orderOf_eq_one (x/y)
    rw [div,pow_one] at one
    exact (div_eq_one_iff_eq yn).mp one
  have nodup : (P.roots.map (fun x : K => c*x^e)).Nodup :=
    (nodup_roots (separable_X_pow_sub_C b char hb)).map_on inj
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset nodup).mpr
    intro x hx
    obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
    apply (mem_roots nzQ).mpr
    have ex : (z^e)^d=(z^d)^e := by simp only [←pow_mul,Nat.mul_comm e d]
    simp [Q,IsRoot.def,mul_pow,hc,ex,hr hz]
  · calc
      Q.roots.card ≤ Q.natDegree := card_roots' Q
      _ = (P.roots.map (fun x : K => c*x^e)).card := by
        rw [dq,Multiset.card_map,splits_iff_card_roots.mp split,dp]


theorem even_binomial_norm {K : Type*} [Field K] {b c : K} {d e : ℕ}
    (hd : 0<d) (even : Even d) (char : (d:K)≠0) (hb : b≠0) (hc : c^d=1)
    (cop : d.Coprime e) (split : (X^d-C b).Splits) :
    ((X^d-C b).roots.map (fun x : K => c*x^e-1)).prod=1-b^e := by
  classical
  let P : K[X] := X^d-C b
  let Q : K[X] := X^d-C (b^e)
  have img : P.roots.map (fun x : K => c*x^e)=Q.roots :=
    coprime_binomial_image hd char hb hc cop split
  have dp : P.natDegree=d := natDegree_X_pow_sub_C
  have dq : Q.natDegree=d := natDegree_X_pow_sub_C
  have card : Q.roots.card=d := by rw [←img,Multiset.card_map,←split.natDegree_eq_card_roots,dp]
  have full : Q.Splits := splits_iff_card_roots.mpr (card.trans dq.symm)
  have monic : Q.Monic := monic_X_pow_sub_C _ hd.ne'
  have at1 := full.eval_eq_prod_roots_of_monic monic 1
  have val : Q.eval 1=1-b^e := by simp [Q]
  have opp : (Q.roots.map (fun z => z-1)).prod=1-b^e := by
    have h := Multiset.prod_map_neg (Q.roots.map (1-·))
    simpa [Multiset.map_map,Function.comp_def,card,even.neg_one_pow,←at1,val] using h
  rw [←img,Multiset.map_map] at opp
  exact opp

#print axioms coprime_binomial_image
#print axioms even_binomial_norm
end
end Erdos478.PrimeLengthSieve
