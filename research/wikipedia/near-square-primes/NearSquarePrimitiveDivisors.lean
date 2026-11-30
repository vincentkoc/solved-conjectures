import FormalConjectures.Wikipedia.PrimesAndPerfectSquares

/-! The primitive prime divisor criterion of Everest and Harman, for the original polynomial. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors

def IsPrimitiveAt (n p : ℕ) : Prop :=
  p.Prime ∧ p ∣ n^2+1 ∧ ∀ m < n, ¬ p ∣ m^2+1

private theorem root_iff (m p : ℕ) :
    p ∣ m^2+1 ↔ (m : ZMod p)^2 = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact add_eq_zero_iff_eq_neg

theorem primitive_iff {n p : ℕ} (hn : 2 ≤ n) :
    IsPrimitiveAt n p ↔ p.Prime ∧ p ∣ n^2+1 ∧ 2*n < p := by
  constructor
  · rintro ⟨hp,hd,first⟩
    refine ⟨hp,hd,?_⟩
    have hnlt : n < p := by
      by_contra! h
      have lt := Nat.mod_lt n hp.pos
      apply first (n % p) (lt.trans_le h)
      rw [root_iff,ZMod.natCast_mod]
      exact (root_iff n p).mp hd
    by_contra! h
    have pne : p ≠ 2*n := by
      intro e
      have hd2 : 2 ∣ p := ⟨n,e⟩
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd2
      omega
    apply first (p-n) (by omega)
    rw [root_iff,Nat.cast_sub hnlt.le,ZMod.natCast_self,zero_sub,neg_sq]
    exact (root_iff n p).mp hd
  · rintro ⟨hp,hd,large⟩
    refine ⟨hp,hd,?_⟩
    intro m hm div
    let _ : Fact p.Prime := ⟨hp⟩
    have same := ((root_iff m p).mp div).trans ((root_iff n p).mp hd).symm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp same with e|e
    · have eq := (ZMod.natCast_eq_natCast_iff m n p).mp e
      change m%p=n%p at eq
      rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
      omega
    · have z : ((m+n : ℕ) : ZMod p) = 0 := by push_cast; rw [e,neg_add_cancel]
      have dvd := (ZMod.natCast_eq_zero_iff (m+n) p).mp z
      have := Nat.le_of_dvd (show 0 < m+n by omega) dvd
      omega

theorem source_type : (type_of% @PrimesAndPerfectSquares.infinite_prime_sq_add_one) =
    ({n : ℕ | Prime (n^2+1)}.Infinite) := rfl

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.primitive_iff
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.source_type

end PrimesAndPerfectSquares.PrimitiveFactors
