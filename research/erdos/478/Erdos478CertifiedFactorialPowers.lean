import Erdos478FrobeniusRemainderCertificates

/-! Binary exponentiation in the dense quotient representation. -/
namespace Erdos478.FrobeniusCertificates

def exponent : List Bool → ℕ
  | [] => 0
  | b::bs => 2*exponent bs+(if b then 1 else 0)

def residueOne (d : ℕ) := 1::List.replicate (d-1) 0

def powerBits (q : ℕ) (rule v : List ℕ) : List Bool → List ℕ
  | [] => residueOne rule.length
  | b::bs =>
    let a := powerBits q rule v bs
    let s := residuesMul q rule a a
    if b then residuesMul q rule v s else s

theorem powerBits_length (q : ℕ) (rule v : List ℕ) (size : v.length=rule.length)
    (pos : 0<rule.length) (bs : List Bool) : (powerBits q rule v bs).length=rule.length := by
  induction bs with
  | nil => simp only [powerBits,residueOne,List.length_cons,List.length_replicate];omega
  | cons b bs ih =>
    cases b
    · exact residuesMul_length q rule _ _ ih pos
    · exact residuesMul_length q rule _ _ size pos

theorem val_powerBits {R : Type*} [CommSemiring R] (q : ℕ) [CharP R q] (x : R) (rule v : List ℕ)
    (size : v.length=rule.length) (pos : 0<rule.length) (power : val x rule=x^rule.length) (bs : List Bool) :
    val x (powerBits q rule v bs)=(val x v)^exponent bs := by
  induction bs with
  | nil => simp [powerBits,exponent,residueOne,val,val_zeros]
  | cons b bs ih =>
    let a := powerBits q rule v bs
    have sqval := val_residuesMul q x rule a a (powerBits_length q rule v size pos bs) pos power
    have va : val x a=(val x v)^exponent bs := ih
    cases b
    · simpa only [powerBits,exponent,Bool.false_eq_true,if_false,Nat.add_zero,two_mul,pow_add,←va] using sqval
    · change val x (residuesMul q rule v (residuesMul q rule a a))=(val x v)^(2*exponent bs+1)
      rw [val_residuesMul q x rule v _ size pos power,sqval,va,two_mul,pow_succ,pow_add]
      ring

#print axioms powerBits_length
#print axioms val_powerBits
end Erdos478.FrobeniusCertificates
