import HosoyaMonicQuadraticIndexTests

/-! At the indices t(t+1), testing with primes detects every ordinary parameter value. -/
namespace Arxiv.«2211.10788».QuadraticIndex
open CongruenceClosure ProgressionClosure AlmostPrimeClosure
open scoped ArithmeticFunction.Omega

private theorem natural_pronic (u : ℤ) : ∃ m : ℕ, u*(u+1)=(m:ℤ)*(m+1) := by
  cases u with
  | ofNat m => exact ⟨m,rfl⟩
  | negSucc m => exact ⟨m,by simp only [Int.negSucc_eq]; ring⟩

/-- For any positive factor count, arbitrarily late admissible parameters
visit precisely the same integral values locally as all unrestricted parameters. -/
theorem pronic_cofinal_iff {r d E k : ℕ} (hd : 0<d) (he : 0<E) (hk : 0<k) (y : ℤ) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ n : ℕ, B<n ∧ Nat.IsAlmostPrime k n ∧
      Hit d r M y (n*(n+1))) ↔
    ∃ m : ℕ, (lucasFibonacciSum (r+d*(m*(m+1))):ℤ)=y := by
  have pr (n : ℕ) : quadratic 1 0 n=n*(n+1) := by unfold quadratic; ring
  have cls := cofinal_quadratic_indices (r:=r) hd he 1 0 k y
  simp only [pr,Nat.cast_zero,Nat.cast_one,zero_sub] at cls
  rw [cls]
  constructor
  · rintro ⟨u,v,sum,_,_,val⟩
    obtain ⟨m,hm⟩ := natural_pronic u
    have h : -(u*v)=(m:ℤ)*(m+1) := by rw [←hm,show v= -1-u by omega]; ring
    rw [h,show (r:ℤ)+d*((m:ℤ)*(m+1))=((r+d*(m*(m+1)):ℕ):ℤ) by push_cast; rfl,signed_nat] at val
    exact ⟨m,val⟩
  · rintro ⟨m,val⟩
    have cop : IsCoprime (m:ℤ) (-1-m) := ⟨-1,-1,by ring⟩
    have gcd := Int.isCoprime_iff_gcd_eq_one.mp cop
    refine ⟨m,-1-m,by ring,by rw [gcd]; decide,by simpa [gcd] using hk,?_⟩
    rw [show (r:ℤ)+d*(-((m:ℤ)*(-1-m)))=((r+d*(m*(m+1)):ℕ):ℤ) by push_cast; ring,signed_nat]
    exact val

/-- In particular the unrestricted pronic values are exactly the candidates
seen by all congruence tests with arbitrarily large prime parameters. -/
theorem prime_pronic_tests_iff (q : ℕ) {E : ℕ} (he : 0<E) :
    (∀ M : ℕ, 0<M → M.Coprime E → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧
      lucasFibonacciSum (p*(p+1)) ≡ q [MOD M]) ↔
    ∃ m : ℕ, lucasFibonacciSum (m*(m+1))=q := by
  simpa only [Hit,Nat.isAlmostPrime_one_iff,one_mul,zero_add,Int.natCast_modEq_iff,Nat.cast_inj]
    using pronic_cofinal_iff (r:=0) (d:=1) (k:=1) (by decide) he (by decide) (q:ℤ)

private theorem strict_upper : StrictMono lucasFibonacciSum := fun _ _ h =>
  Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left 2 (Nat.fib_mono h.le)) (Nat.fib_add_two_strictMono h)

/-- The prime 5 survives all tests but is never attained at p(p+1) for prime p. -/
theorem five_pronic_false_positive :
    (∀ M : ℕ, 0<M → ∀ B : ℕ, ∃ p : ℕ, B<p ∧ p.Prime ∧
      lucasFibonacciSum (p*(p+1)) ≡ 5 [MOD M]) ∧
    (∀ p : ℕ, p.Prime → lucasFibonacciSum (p*(p+1))≠5) := by
  constructor
  · have localHits := (prime_pronic_tests_iff 5 (E:=1) (by decide)).mpr ⟨1,by decide⟩
    exact fun M mp => localHits M mp (by simp)
  · intro p pp
    have big : 2<p*(p+1) := by nlinarith [pp.two_le]
    have grow := strict_upper big
    have val : lucasFibonacciSum 2=5 := by decide
    omega

/-- Such false positives are unbounded as integer values: each composite natural
parameter gives a different value that no prime parameter attains. -/
theorem unbounded_pronic_false_positives (B : ℕ) :
    ∃ q : ℕ, B<q ∧
      (∀ M : ℕ, 0<M → ∀ L : ℕ, ∃ p : ℕ, L<p ∧ p.Prime ∧
        lucasFibonacciSum (p*(p+1)) ≡ q [MOD M]) ∧
      ∀ p : ℕ, p.Prime → lucasFibonacciSum (p*(p+1))≠q := by
  let m := 2*(B+2)
  let idx := m*(m+1)
  have big : B < idx := by dsimp [idx,m]; nlinarith
  have composite : ¬m.Prime := by
    intro prime
    have dv : 2∣m := dvd_mul_right ..
    rcases (Nat.dvd_prime prime).mp dv with h|h
    · omega
    · dsimp [m] at h
      omega
  refine ⟨_,big.trans_le (strict_upper.id_le idx),?_,?_⟩
  · have localHits := (prime_pronic_tests_iff (lucasFibonacciSum idx) (E:=1) (by decide)).mpr ⟨m,rfl⟩
    exact fun M mp => localHits M mp (by simp)
  · intro p pp eq
    have same := strict_upper.injective eq
    change p*(p+1)=m*(m+1) at same
    have zero : ((p:ℤ)-(m:ℤ))*(p+m+1)=0 := by
      have h : (p:ℤ)*(p+1)=(m:ℤ)*(m+1) := by exact_mod_cast same
      linear_combination h
    rcases mul_eq_zero.mp zero with h|h
    · exact composite (by rwa [show m=p by omega])
    · omega

#print axioms unbounded_pronic_false_positives
#print axioms pronic_cofinal_iff
#print axioms prime_pronic_tests_iff
#print axioms five_pronic_false_positive
end Arxiv.«2211.10788».QuadraticIndex
