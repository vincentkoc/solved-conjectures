import Mathlib

/-! # uniqueness of products of small powers of two and three -/

open scoped Pointwise

namespace Green51FrobeniusCubicOrbit

theorem products_injective {a b c d : ℕ} (h : 2^a*3^b=2^c*3^d) : a=c ∧ b=d := by
  have two (x y : ℕ) : (2^x*3^y).factorization 2=x := by
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_pow]
    simp [Nat.Prime.factorization Nat.prime_three]
  have left : a=c := (two a b).symm.trans ((congrArg (fun n : ℕ => n.factorization 2) h).trans (two c d))
  subst c
  exact ⟨rfl,Nat.pow_right_injective (by decide : 1<3) (Nat.eq_of_mul_eq_mul_left (by positivity) h)⟩

theorem period_reduce {m d : ℕ} (hm : 2^m ≡ 1 [MOD d]) (k : ℕ) : 2^k ≡ 2^(k%m) [MOD d] := by
  calc
    2^k = 2^(k%m+m*(k/m)) := congrArg (2^·) (Nat.mod_add_div k m).symm
    _ = 2^(k%m)*(2^m)^(k/m) := by rw [pow_add,pow_mul]
    _ ≡ 2^(k%m)*1^(k/m) [MOD d] := (hm.pow (k/m)).mul_left _
    _ = _ := by simp

theorem product_residue {m d e : ℕ} (hm : 2^m ≡ 1 [MOD d]) (he : 2^e ≡ 3 [MOD d]) (a b : ℕ) :
    2^a*3^b ≡ 2^((a+e*b)%m) [MOD d] := by
  calc
    2^a*3^b ≡ 2^a*(2^e)^b [MOD d] := ((he.pow b).symm).mul_left _
    _ = 2^(a+e*b) := by rw [pow_add,pow_mul]
    _ ≡ _ [MOD d] := period_reduce hm _

end Green51FrobeniusCubicOrbit

#print axioms Green51FrobeniusCubicOrbit.products_injective
#print axioms Green51FrobeniusCubicOrbit.period_reduce
#print axioms Green51FrobeniusCubicOrbit.product_residue
