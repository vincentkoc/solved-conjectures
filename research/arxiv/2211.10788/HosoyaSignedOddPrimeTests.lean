import LucasFibonacciCofinitePrimeTests

/-! Odd-index prime tests force a signed odd representative, even after any finite omissions. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open CongruenceClosure PrimeObstruction

private theorem odd_discriminant_at_hit {n p y : ℕ} (hn : Odd n)
    (hit : lucasFibonacciSum n ≡ y [MOD p]) : IsSquare ((5*(y:ℤ)^2-44:ℤ):ZMod p) := by
  obtain ⟨v,hv⟩ : IsSquare (5*(lucasFibonacciSum n:ℤ)^2-44) := by
    refine ⟨2*(lucasFibonacciSum (n+1):ℤ)-lucasFibonacciSum n,?_⟩
    have eq := upper_signed_pell n
    rw [hn.neg_one_pow] at eq
    linear_combination -eq
  have hu := (ZMod.natCast_eq_natCast_iff ..).mpr hit
  refine ⟨(v:ZMod p),?_⟩
  have eq := congrArg (fun z : ℤ => (z:ZMod p)) hv
  push_cast at eq ⊢
  rwa [hu] at eq

private theorem omit_even_value {y B : ℕ} (hfive : y≠5) (sq : IsSquare (5*(y:ℤ)^2+44)) :
    ∃ p>B, p.Prime ∧ ∀ n : ℕ, Odd n → ¬lucasFibonacciSum n ≡ y [MOD p] := by
  let C := 5*(y:ℤ)^2-44
  have ns := (even_discriminant_data y hfive sq).1
  obtain ⟨M,r,_,hM,hr,cl⟩ := two_nonsquares_prime_progression ns ns
  obtain ⟨p,big,pr,modr⟩ := Nat.forall_exists_prime_gt_and_modEq B hM.ne' hr
  let : Fact p.Prime := ⟨pr⟩
  obtain ⟨h4,ns',_⟩ := cl p pr modr
  refine ⟨p,big,pr,?_⟩
  intro n hn hit
  have square : IsSquare (C:ZMod p) := odd_discriminant_at_hit hn hit
  rcases Int.natAbs_eq C with h|h
  · have eq : (C:ZMod p)=(C.natAbs:ZMod p) := by
      simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ZMod p)) h
    exact ns' (eq ▸ square)
  · have eq : (C:ZMod p)= -(C.natAbs:ZMod p) := by
      simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (fun z : ℤ => (z:ZMod p)) h
    rw [eq] at square
    have neg := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega : p%4≠3)
    exact ns' (by simpa using neg.mul square)

theorem signed_odd_of_prime_tests {y B : ℕ}
    (tested : ∀ p>B, p.Prime → ∃ n : ℕ, Odd n ∧ lucasFibonacciSum n ≡ y [MOD p]) :
    ∃ w : ℤ, Odd w ∧ signed w=y := by
  have orbit := (cofinite_prime_tests y (Set.Iic B) (Set.finite_Iic B)).mp (by
    intro p pr hn
    obtain ⟨n,_,hit⟩ := tested p (by simpa using hn) pr
    exact ⟨n,hit⟩)
  rcases orbit with ⟨n,rfl⟩ | three | ⟨a,rfl⟩
  · rcases Nat.even_or_odd n with he|ho
    · by_cases h : lucasFibonacciSum n=5
      · exact ⟨-3,by decide,by rw [h];decide⟩
      have sq : IsSquare (5*(lucasFibonacciSum n:ℤ)^2+44) := by
        refine ⟨2*(lucasFibonacciSum (n+1):ℤ)-lucasFibonacciSum n,?_⟩
        have eq := upper_signed_pell n
        rw [he.neg_one_pow] at eq
        linear_combination -eq
      obtain ⟨p,big,pr,no⟩ := omit_even_value (B:=B) h sq
      obtain ⟨m,hm,hit⟩ := tested p big pr
      exact (no m hm hit).elim
    · exact ⟨n,by exact_mod_cast ho,signed_nat n⟩
  · exact ⟨-1,by decide,by rw [three];decide⟩
  · refine ⟨-((2*a+1+2:ℕ):ℤ),⟨-(a:ℤ)-2,by push_cast;ring⟩,?_⟩
    rw [signed_lower,show 2*a+1+1=2*(a+1) by omega,pow_mul]
    simp

#print axioms signed_odd_of_prime_tests
end Arxiv.«2211.10788».PrimeIndexSeparation
