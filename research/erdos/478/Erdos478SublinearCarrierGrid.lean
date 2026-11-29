import Erdos478SumsetEndpointRelation

/-! With a larger fixed number of endpoints, affine dependence holds for
carriers at every fixed sublinear power of the modulus. -/
namespace Erdos478.DoublingErasures
open Finset
open scoped Pointwise
noncomputable section

def capacity (K m : ℕ) := (m+1)*(K^4+1)

def growthConstant (K m : ℕ) := (capacity K m+1)^(K^4)*K^2

theorem scale_fits_grid {K m p M B : ℕ} (bp : 0<B) (root : p≤B^(capacity K m+1))
    (large : (growthConstant K m)^(m+1)≤B) (size : M^(m+1)≤p^m) :
    (capacity K m*B+1)^(K^4)*(K^2*M)<(B+1)^(capacity K m) := by
  let q := K^4
  let e := m*(q+1)+1
  let s := capacity K m
  let C := growthConstant K m
  have split : q+e=s := by dsimp [e,q,s,capacity];ring
  have exp : e*(m+1)=(s+1)*m+1 := by dsimp [e,s,q,capacity];ring
  have power : C*M≤B^e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (Nat.zero_le _)
    calc
      (C*M)^(m+1)=C^(m+1)*M^(m+1) := mul_pow ..
      _≤B*(B^(s+1))^m := Nat.mul_le_mul large (size.trans (Nat.pow_le_pow_left root _))
      _=(B^e)^(m+1) := by rw [←pow_mul,←pow_mul,exp,pow_succ']
  have growth : (s*B+1)^q≤((s+1)*B)^q :=
    Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) _
  calc
    _≤((s+1)*B)^q*(K^2*M) := Nat.mul_le_mul_right _ growth
    _=B^q*(C*M) := by dsimp [C,growthConstant,s,q];rw [mul_pow];ring
    _≤B^q*B^e := Nat.mul_le_mul_left _ power
    _=B^s := by rw [←pow_add,split]
    _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by dsimp [s,capacity];positivity)

theorem relation_in_small_doubling_carrier {p K m B : ℕ} (bp : 0<B)
    (root : p≤B^(capacity K m+1)) (large : (growthConstant K m)^(m+1)≤B)
    (A : Finset (ZMod p)) (small : (A+A).card≤K*A.card) (size : A.card^(m+1)≤p^m)
    (x : Fin (capacity K m) → ZMod p) (z : ZMod p) (inside : ∀ i,x i∈A) (centre : z∈A) :
    ∃ a : Fin (capacity K m) → ℤ,a≠0 ∧ (∀ i,(a i).natAbs≤B) ∧
      ∑ i,(a i:ZMod p)*x i=(∑ i,(a i:ZMod p))*z :=
  relation_of_sumset_size A x z inside centre ((doubling_polynomial_growth A ⟨z,centre⟩ small _).trans_lt
    (scale_fits_grid bp root large size))

#print axioms scale_fits_grid
#print axioms relation_in_small_doubling_carrier
end
end Erdos478.DoublingErasures
