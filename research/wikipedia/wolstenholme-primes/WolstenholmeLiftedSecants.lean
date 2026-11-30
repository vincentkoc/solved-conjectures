import WolstenholmeResiduePolynomial

/-! The field factorization makes the linearized row accurate through the fifth power. -/
namespace WolstenholmePrime.BinomialRows
open Finset Polynomial

theorem pairPoly_lift {p h : ℕ} [Fact p.Prime] (ph : p=2*h+1) (pos : 0<h) :
    ∃ S : ℤ[X], pairPoly p h = X^h-C 1+C (p:ℤ)*S := by
  let T : ℤ[X] := pairPoly p h-(X^h-C 1)
  have zero : T.map (Int.castRingHom (ZMod p))=0 := by simp [T,pairPoly_mod ph pos]
  have div : C (p:ℤ) ∣ T := by
    apply (C_dvd_iff_dvd_coeff _ _).mpr
    intro j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
    have z := congrArg (fun f : (ZMod p)[X] => f.coeff j) zero
    simpa only [coeff_map,coeff_zero,Int.coe_castRingHom] using z
  obtain ⟨S,e⟩ := div
  exact ⟨S,by change pairPoly p h-(X^h-C 1)=_ at e;linear_combination e⟩

theorem polynomial_secants (P : ℤ[X]) (K : ℤ) :
    ∃ c : ℤ, ∀ x y : ℤ, ∃ t : ℤ,
      P.eval (K*x)-P.eval (K*y)=(x-y)*(K*c+K^2*t) := by
  induction P using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨c,a⟩ := hf
    obtain ⟨b,z⟩ := hg
    refine ⟨c+b,?_⟩
    intro x y
    obtain ⟨t,u⟩ := a x y
    obtain ⟨v,w⟩ := z x y
    refine ⟨t+v,?_⟩
    simp only [eval_add]
    linear_combination u+w
  | monomial n a =>
    rcases n with _|n
    · exact ⟨0,fun x y => ⟨0,by simp⟩⟩
    rcases n with _|n
    · exact ⟨a,fun x y => ⟨0,by simp [eval_monomial];ring⟩⟩
    refine ⟨0,?_⟩
    intro x y
    obtain ⟨t,ht⟩ := sub_dvd_pow_sub_pow x y (n+2)
    refine ⟨a*K^n*t,?_⟩
    simp only [eval_monomial,mul_pow]
    rw [show K^(n+2)=K^n*K^2 by rw [pow_add]]
    linear_combination a*K^n*K^2*ht

theorem row_eval (p h : ℕ) (ph : p=2*h+1) (a : ℕ) :
    ((p-1).factorial:ℤ)*(row p a:ℤ)=(pairPoly p h).eval ((p:ℤ)^2*shape a) := by
  have z := congrArg (fun k : ℕ => (k:ℤ)) (paired_product h a p ph)
  simp only [pairPoly,eval_prod,eval_add,eval_X,eval_C]
  rw [Fin.prod_univ_eq_prod_range (fun i : ℕ => (p:ℤ)^2*shape a+(((i+1)*(p-(i+1)):ℕ):ℤ)) h]
  simpa only [Nat.cast_prod,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_pow,shape,add_comm] using z

theorem fifth_secants {p h : ℕ} [Fact p.Prime] (ph : p=2*h+1) (large : 3≤h) :
    ∃ c : ℤ, ∀ x y : ℤ, ∃ t : ℤ,
      (pairPoly p h).eval ((p:ℤ)^2*x)-(pairPoly p h).eval ((p:ℤ)^2*y) =
        (x-y)*((p:ℤ)^3*c+(p:ℤ)^5*t) := by
  obtain ⟨S,e⟩ := pairPoly_lift ph (by omega)
  obtain ⟨c,sec⟩ := polynomial_secants S ((p:ℤ)^2)
  refine ⟨c,?_⟩
  intro x y
  obtain ⟨t,ht⟩ := sec x y
  obtain ⟨v,hv⟩ := sub_dvd_pow_sub_pow x y h
  have scale : ((p:ℤ)^2)^h=(p:ℤ)^5*(p:ℤ)^(2*h-5) := by
    rw [← pow_mul,← pow_add,show 5+(2*h-5)=2*h by omega]
  refine ⟨(p:ℤ)^(2*h-5)*v+t,?_⟩
  rw [e]
  simp only [eval_add,eval_sub,eval_pow,eval_X,eval_C,eval_mul,mul_pow,scale]
  linear_combination (p:ℤ)*ht+(p:ℤ)^5*(p:ℤ)^(2*h-5)*hv

#print axioms WolstenholmePrime.BinomialRows.pairPoly_lift
#print axioms WolstenholmePrime.BinomialRows.polynomial_secants
#print axioms WolstenholmePrime.BinomialRows.row_eval
#print axioms WolstenholmePrime.BinomialRows.fifth_secants

end WolstenholmePrime.BinomialRows
