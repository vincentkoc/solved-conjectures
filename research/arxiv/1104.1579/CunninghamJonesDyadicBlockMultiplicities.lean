import CunninghamJonesFiniteWildResidues

/-! Exact binary multiplicities of the finite Jones family from its odd part. -/
namespace CunninghamChain.JonesFactorCounting
open Polynomial UniqueFactorizationMonoid
open scoped Polynomial Classical
noncomputable section

def binaryWeight (g F : Binary) : ℕ := (normalizedFactors F).count g

theorem finite_binary_weights (a h d : ℕ) (odd : Odd d) (g : Binary) :
    binaryWeight g ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod) +
      (if g=X-1 then 1 else 0) =
    (if g=X then 1 else 0) + 2^h * (if g∈normalizedFactors (X^d-1:Binary) then 1 else 0) := by
  let Y : Binary := X^d-1
  have pos : 0<2^h*d := Nat.mul_pos (by positivity) odd.pos
  have yn : Y≠0 := by simpa [Y] using X_pow_sub_C_ne_zero odd.pos (1:ZMod 2)
  have Fm := ((jonesSumPolynomial_shape (4*a+2) _).2 pos).map (Int.castRingHom ℤ_[2])
  have fn : ((finiteModel (4*a+2) (2^h*d)).map PadicInt.toZMod)≠0 := (Fm.map _).ne_zero
  have im : Irreducible (X-1:Binary) := by simpa using irreducible_X_sub_C (1:ZMod 2)
  have mm : (X-1:Binary).Monic := by simpa using monic_X_sub_C (1:ZMod 2)
  have sf : Squarefree Y := (X_pow_sub_one_separable_iff.mpr (ZMod.natCast_ne_zero_iff_odd.mpr odd)).squarefree
  have sfCount : (normalizedFactors Y).count g=if g∈normalizedFactors Y then 1 else 0 := by
    split_ifs with mem
    · exact Multiset.count_eq_one_of_mem ((squarefree_iff_nodup_normalizedFactors yn).mp sf) mem
    · exact Multiset.count_eq_zero.mpr mem
  have poly := finite_binary a (2^h*d)
  rw [odd_part_binary] at poly
  have eq := congrArg (fun F : Binary => (normalizedFactors F).count g) poly
  change (normalizedFactors (_*_)).count g=(normalizedFactors (X*Y^(2^h))).count g at eq
  rw [normalizedFactors_mul im.ne_zero fn,normalizedFactors_mul X_ne_zero (pow_ne_zero _ yn),
    normalizedFactors_irreducible im,normalizedFactors_irreducible irreducible_X,
    normalizedFactors_pow,Multiset.count_add,Multiset.count_add,Multiset.count_nsmul,
    mm.normalize_eq_self,monic_X.normalize_eq_self,sfCount] at eq
  simpa [binaryWeight,Y,Multiset.count_singleton,Nat.add_comm,eq_comm] using eq

#print axioms finite_binary_weights
end
end CunninghamChain.JonesFactorCounting
