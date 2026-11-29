import Green33TilingParityImbalance
import Green33PrimeFactorSieveCost

/-! Direct parity tilings have squared imbalance at least a power
arbitrarily close to the square of the total number of labels. -/
namespace Green33ParityVariance
open Finset Green33TotientObstruction Green33TilingObstruction
open scoped Classical Pointwise

def loss (a b:ℕ):ℕ:=((a:ℤ)-b).natAbs^2+a+b

private theorem loss_cast (a b:ℕ):(loss a b:ℤ)=((a:ℤ)-b)^2+a+b:=by
  simp [loss,sq_abs]

theorem size_cost (N:ℕ) [NeZero N] (large:1<N) (A B:Finset (ZMod N)) (s t:ZMod N)
    (ra:reflected A s) (rb:reflected B t) (tile:direct A B) (cover:(A-A)∪(B-B)=univ) :
    (A.card+B.card)^2≤6*4^N.primeFactors.card*loss A.card B.card := by
  let u:=min (A.card:ℤ) B.card
  let r:=N.primeFactors.card
  let w:ℤ:=loss A.card B.card
  have eq:w=((A.card:ℤ)-B.card)^2+A.card+B.card:=loss_cast ..
  have prime:=prime_imbalance N large A B s t ra rb tile cover
  change 2*(N.totient:ℤ)*u^2≤(2:ℤ)^r*N*_ at prime
  rw [←eq] at prime
  have tot:(N:ℤ)≤(2:ℤ)^r*N.totient:=by exact_mod_cast totient_factor_cost N
  have first:2*(N:ℤ)*u^2≤(2:ℤ)^r*(2*N.totient*u^2):=by
    have x:=mul_le_mul_of_nonneg_right tot (show 0≤2*u^2 by positivity)
    linarith only [x]
  have second:=mul_le_mul_of_nonneg_left prime (show 0≤(2:ℤ)^r by positivity)
  have pow: (2:ℤ)^r*2^r=4^r:=by rw [←mul_pow];norm_num
  have bound:2*u^2≤(4:ℤ)^r*w:=by
    apply le_of_mul_le_mul_left (a:=(N:ℤ)) _ (by exact_mod_cast (NeZero.pos N))
    calc
      (N:ℤ)*(2*u^2)≤(2:ℤ)^r*(2*N.totient*u^2):=by linarith only [first]
      _≤_:=second
      _=(N:ℤ)*(4^r*w):=by rw [←pow];ring
  have sum:((A.card:ℤ)+B.card)^2≤8*u^2+2*((A.card:ℤ)-B.card)^2:=by
    rcases le_total (A.card:ℤ) B.card with a|b
    · dsimp only [u];rw [min_eq_left a];nlinarith only [sq_nonneg (3*(A.card:ℤ)-B.card)]
    dsimp only [u];rw [min_eq_right b];nlinarith only [sq_nonneg (3*(B.card:ℤ)-A.card)]
  have pos:1≤(4:ℤ)^r:=one_le_pow₀ (by decide)
  have wz:0≤w:=by dsimp [w];positivity
  have wle:=mul_le_mul_of_nonneg_right pos wz
  have sub:((A.card:ℤ)-B.card)^2≤w:=by rw [eq];linarith only [Nat.cast_nonneg (α:=ℤ) A.card,Nat.cast_nonneg (α:=ℤ) B.card]
  have final:((A.card:ℤ)+B.card)^2≤6*(4:ℤ)^r*w:=by nlinarith only [bound,sum,wle,sub]
  dsimp only [w,r] at final
  exact_mod_cast final

/-- The constant depends only on the chosen exponent. This integral
form requires neither logarithms nor a rate for the number of primes. -/
theorem all_exponents (j:ℕ) (N:ℕ) [NeZero N] (large:1<N) (A B:Finset (ZMod N)) (s t:ZMod N)
    (ra:reflected A s) (rb:reflected B t) (tile:direct A B) (cover:(A-A)∪(B-B)=univ) :
    (A.card+B.card)^(2*j)≤(6^j*(4^j)^(4^j))*N*(loss A.card B.card)^j := by
  let r:=N.primeFactors.card
  have base:=Nat.pow_le_pow_left (size_cost N large A B s t ra rb tile cover) j
  have cost:=prime_count_cost N (4^j) (NeZero.pos N) (Nat.one_le_pow _ _ (by decide))
  have exp:(4^r:ℕ)^j=(4^j)^r:=by simp only [←pow_mul,Nat.mul_comm r j]
  rw [←pow_mul,mul_pow,mul_pow,show (4^N.primeFactors.card)^j=(4^j)^r from exp] at base
  change (4^j)^r≤_ at cost
  calc
    _≤_:=base
    _≤6^j*((4^j)^(4^j)*N)*(loss A.card B.card)^j:=by gcongr
    _=_:=by ring

#print axioms size_cost
#print axioms all_exponents
end Green33ParityVariance
