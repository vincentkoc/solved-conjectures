import HosoyaAmplitudeBinomials

/-! After a finite frequency projection an irreducible binomial allows a monomial factor only. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial HosoyaRadicalClasses
noncomputable section
variable {K : Type*} [Field K]

private theorem monomial_of_dvd_power {P : K[X]} {n : ℕ} (dvd : P ∣ X^n) :
    ∃ k : ℕ, ∃ c : K, P = C c*X^k := by
  obtain ⟨k,_,assoc⟩ := (dvd_prime_pow (prime_X (R:=K)) n).mp dvd
  obtain ⟨u,hu⟩ := assoc.symm
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp u.isUnit
  exact ⟨k,c,by rw [←hu,←hc,mul_comm]⟩

theorem monomial_factor_of_binomial {P Q H : K[X]} {a : K} {m : ℕ}
    (irr : Irreducible H) (nz : a ≠ 0) (prod : P*Q=C a*X^m*H) :
    (∃ k : ℕ, ∃ c : K, P=C c*X^k) ∨ (∃ k : ℕ, ∃ c : K, Q=C c*X^k) := by
  have right {S T : K[X]} (eq : S*T=C a*X^m*H) (h : H ∣ S) :
      ∃ k : ℕ, ∃ c : K, T=C c*X^k := by
    obtain ⟨w,rfl⟩ := h
    have cancel : T*w=C a*X^m := mul_left_cancel₀ irr.ne_zero <| calc
      H*(T*w)=(H*w)*T := by ring
      _ = C a*X^m*H := eq
      _ = _ := mul_comm _ _
    apply monomial_of_dvd_power (n:=m)
    refine ⟨w*C a⁻¹,?_⟩
    rw [←mul_assoc,cancel,show C a*X^m*C a⁻¹=X^m*(C a*C a⁻¹) by ring,←map_mul]
    simp [nz]
  have dvd : H ∣ P*Q := prod ▸ dvd_mul_left _ _
  rcases irr.prime.dvd_or_dvd dvd with h|h
  · exact Or.inr (right prod h)
  · exact Or.inl (right ((mul_comm Q P).trans prod) h)

theorem monomial_of_two_terms {P Q : K[X]} {a b : K} {i j : ℕ} (db : b≠0)
    (lt : i<j) (irr : Irreducible (X^(j-i)-C (-(a/b))))
    (prod : P*Q=C a*X^i+C b*X^j) :
    (∃ k : ℕ, ∃ c : K, P=C c*X^k) ∨ (∃ k : ℕ, ∃ c : K, Q=C c*X^k) := by
  apply monomial_factor_of_binomial (a:=b) (m:=i) irr db
  rw [prod,map_neg,sub_neg_eq_add]
  have pow : (X:K[X])^j=X^i*X^(j-i) := by rw [←pow_add,Nat.add_sub_of_le lt.le]
  have coeff : C b*C (a/b)=C a := by rw [←map_mul]; congr 1; field_simp
  rw [pow,←coeff]
  ring

#print axioms monomial_of_two_terms
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
