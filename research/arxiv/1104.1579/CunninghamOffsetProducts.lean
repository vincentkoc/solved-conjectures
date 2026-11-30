import CunninghamPairedLocalExponent

/-! Multiplicative coordinates for paired Jones prefixes with a seed offset. -/
namespace CunninghamChain.ShiftedDivisor
open Finset PairedFixedDivisor

def branch (b : Bool) (k x : ℕ) :=
  ∏ i∈range k, if b then firstKindTerm x i else secondKindTerm x i

def paired (h k x : ℕ) := branch true k (x+h)*branch false k x

theorem branch_pos (b : Bool) (k : ℕ) {x : ℕ} (xp : 0<x) : 0<branch b k x := by
  apply prod_pos
  intro i _
  cases b
  · exact (site_positive xp i).2
  · exact (site_positive xp i).1

theorem paired_pos (h k : ℕ) {x : ℕ} (xp : 0<x) : 0<paired h k x :=
  Nat.mul_pos (branch_pos true k (by omega)) (branch_pos false k xp)

theorem paired_zero (k x : ℕ) : paired 0 k x=prefixProduct k x := by
  simp [paired,branch,prefixProduct,prod_mul_distrib]

def word {R : Type*} [CommRing R] (k : ℕ) (a : R) := ∏ i∈range k, ((2:R)^i*a-1)

def coordinate {m : ℕ} (b : Bool) (x : ℕ) : ZMod m :=
  if b then (x:ZMod m)+1 else 1-(x:ZMod m)

theorem word_add {R : Type*} [CommRing R] (j k : ℕ) (a : R) :
    word (j+k) a=word j a*word k (2^j*a) := by
  unfold word
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [pow_add];ring

theorem branch_mod {m x : ℕ} (xp : 0<x) (b : Bool) (k : ℕ) :
    (branch b k x:ZMod m)=(if b then 1 else (-1:ZMod m)^k)*word k (coordinate b x) := by
  cases b
  · simp only [branch,Bool.false_eq_true,if_false,Nat.cast_prod,coordinate,word]
    have sign (i : ℕ) : (secondKindTerm x i:ZMod m) =
        (-1:ZMod m)*((2:ZMod m)^i*(1-x)-1) := by rw [second_mod xp];ring
    simp only [sign,prod_mul_distrib,prod_const,card_range]
  · simp [branch,word,coordinate,first_mod]

theorem paired_congr {m x y : ℕ} (xp : 0<x) (yp : 0<y) (eq : x ≡ y [MOD m]) (h k : ℕ) :
    paired h k x ≡ paired h k y [MOD m] := by
  rw [←ZMod.natCast_eq_natCast_iff] at eq ⊢
  simp only [paired,Nat.cast_mul,branch_mod (by omega : 0<x+h),branch_mod (by omega : 0<y+h),
    branch_mod xp,branch_mod yp,coordinate,Nat.cast_add,eq]

theorem val_congr {q x y v : ℕ} (pr : q.Prime) (xp : 0<x) (yp : 0<y)
    (eq : x ≡ y [MOD q^(v+1)]) (h k : ℕ) (hy : (paired h k y).factorization q=v) :
    (paired h k x).factorization q=v := by
  have congr := paired_congr xp yp eq h k
  have le (i : ℕ) (small : i≤v+1) : i≤(paired h k x).factorization q ↔ i≤v := by
    rw [←hy,←pr.pow_dvd_iff_le_factorization (paired_pos h k xp).ne',
      ←pr.pow_dvd_iff_le_factorization (paired_pos h k yp).ne']
    exact congr.dvd_iff (pow_dvd_pow q small)
  have low := (le v (by omega)).mpr le_rfl
  have high := le (v+1) le_rfl
  omega

#print axioms paired_zero
#print axioms word_add
#print axioms branch_mod
#print axioms val_congr
end CunninghamChain.ShiftedDivisor
