import Erdos478TruncatedDoublingGrid

/-! Choosing enough independent endpoints absorbs the power-size bound
of the carrier, the growth of its product sets and the exceptional-prime height. -/
namespace Erdos478.MultiplicativeErasures
noncomputable section

def wordDimension (K m : ℕ) := (K^4+1)*(m+1)+2*m+1
def wordConstant (K m : ℕ) := (wordDimension K m+1)^(K^4+1)*K^2

theorem word_scale_fits {K m p M B : ℕ} (bp : 0<B) (root : p≤B^(wordDimension K m+2))
    (high : wordConstant K m^(m+1)≤B) (size : M^(m+1)≤p^m) :
    (wordDimension K m*B+1)^(K^4+1)*(K^2*M)<(B+1)^(wordDimension K m) := by
  let q := K^4+1
  let s := wordDimension K m
  let e := q*m+2*m+1
  let C := wordConstant K m
  have split : q+e=s := by dsimp [q,e,s,wordDimension];ring
  have cal : e*(m+1)=(s+2)*m+1 := by dsimp [e,s,q,wordDimension];ring
  have cap : C*M≤B^e := by
    apply le_of_pow_le_pow_left₀ (Nat.succ_ne_zero m) (Nat.zero_le _)
    calc
      _=C^(m+1)*M^(m+1) := mul_pow ..
      _≤B*(B^(s+2))^m := Nat.mul_le_mul high (size.trans (Nat.pow_le_pow_left root _))
      _=_ := by rw [←pow_mul,←pow_mul,cal,pow_succ']
  have grow : (s*B+1)^q≤((s+1)*B)^q := Nat.pow_le_pow_left (by rw [Nat.add_mul,one_mul];omega) _
  calc
    _≤((s+1)*B)^q*(K^2*M) := Nat.mul_le_mul_right _ grow
    _=B^q*(C*M) := by dsimp [C,wordConstant,s,q];rw [mul_pow];ring
    _≤B^q*B^e := Nat.mul_le_mul_left _ cap
    _=B^s := by rw [←pow_add,split]
    _<_ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by dsimp [s,wordDimension];omega)

#print axioms word_scale_fits
end
end Erdos478.MultiplicativeErasures
