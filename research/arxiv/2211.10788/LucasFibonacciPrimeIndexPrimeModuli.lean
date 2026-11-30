import HosoyaPrimeModulusIndexReading
import HosoyaSignedOddPrimeTests
import LucasFibonacciPrimeIndexClosure

/-! The closure of the Lucas–Fibonacci sum at prime indices using only large prime moduli. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation
open CongruenceClosure ProgressionClosure AlmostPrimeClosure

private theorem unit_hits {y : ℕ} (hy : y=3 ∨ y=4) (M : ℕ) (pos : 0<M) (K : ℕ) :
    ∃ n>K, n.Prime ∧ lucasFibonacciSum n ≡ y [MOD M] := by
  have h := prime_cofinal_iff (r:=0) (d:=1) (E:=1) (by decide) (by decide) (y:ℤ)
  have four : signed (1:ℤ)=4 := by decide
  have three : signed (-1:ℤ)=3 := by decide
  simp only [Hit,one_mul,zero_add,Nat.cast_zero,Nat.cast_one,zero_sub,four,three,
    Int.natCast_modEq_iff] at h
  apply h.mpr _ M pos (Nat.coprime_one_right M) K
  rcases hy with rfl|rfl <;> norm_num

/-- After fixing any lower cutoff for the prime indices, only exact values above
the cutoff and the two signed unit values pass every sufficiently large prime test. -/
theorem prime_index_cutoff (y B K : ℕ) :
    (∀ p>B, p.Prime → ∃ n>K, n.Prime ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      (∃ n>K, n.Prime ∧ lucasFibonacciSum n=y) ∨ y=3 ∨ y=4 := by
  constructor
  · intro tested
    by_cases actual : ∃ n>K, n.Prime ∧ lucasFibonacciSum n=y
    · exact Or.inl actual
    right
    let cutoff := max B (max y 5)
    have oddHits (p : ℕ) (big : cutoff<p) (pr : p.Prime) :
        ∃ n>K, n.Prime ∧ Odd n ∧ lucasFibonacciSum n ≡ y [MOD p] := by
      have bounds : B<p ∧ y<p ∧ 5<p := by dsimp [cutoff] at big; omega
      obtain ⟨n,large,prime,hit⟩ := tested p bounds.1 pr
      refine ⟨n,large,prime,prime.odd_of_ne_two ?_,hit⟩
      rintro rfl
      have five : lucasFibonacciSum 2=5 := by decide
      exact actual ⟨_,large,prime,hit.eq_of_lt_of_lt (five ▸ bounds.2.2) bounds.2.1⟩
    obtain ⟨w,hw,val⟩ := signed_odd_of_prime_tests (B:=cutoff) (y:=y) (by
      intro p big pr
      obtain ⟨n,_,_,ho,hit⟩ := oddHits p big pr
      exact ⟨n,ho,hit⟩)
    by_cases unit : w.natAbs=1
    · have cases : w= -1 ∨ w=1 := by omega
      rcases cases with rfl|rfl
      · have : signed (-1)=3 := by decide
        omega
      · have : signed 1=4 := by decide
        omega
    obtain ⟨q,prime,div⟩ := Nat.exists_prime_and_dvd unit
    have qdiv : (q:ℤ)∣w := Int.natAbs_dvd_natAbs.mp (by simpa using div)
    have odd : Odd q := prime.odd_of_ne_two (by
      rintro rfl
      obtain ⟨t,ht⟩ := qdiv
      obtain ⟨j,hj⟩ := hw
      push_cast at ht
      omega)
    obtain ⟨p,big,pr,read⟩ := prime_confines_signed_divisor prime odd hw qdiv (max cutoff (lucasFibonacciSum q))
    obtain ⟨n,large,hn,ho,hit⟩ := oddHits p (by omega) pr
    have eq : (lucasFibonacciSum n:ZMod p)=signed w := by
      rw [val]
      exact_mod_cast (ZMod.natCast_eq_natCast_iff ..).mpr hit
    have qn := (Nat.prime_dvd_prime_iff_eq prime hn).mp (read n ho eq)
    subst n
    apply (actual ⟨q,large,hn,hit.eq_of_lt_of_lt (by omega) (by dsimp [cutoff] at big;omega)⟩).elim
  · rintro (⟨n,h,pr,eq⟩|hu) p _ prime
    · exact ⟨n,h,pr,eq ▸ Nat.ModEq.refl _⟩
    · exact unit_hits hu p prime.pos K

theorem cofinite_prime_index_cutoff (y K : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∃ n>K, n.Prime ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      (∃ n>K, n.Prime ∧ lucasFibonacciSum n=y) ∨ y=3 ∨ y=4 := by
  obtain ⟨B,bound⟩ := finite.bddAbove
  constructor
  · intro h
    exact (prime_index_cutoff y B K).mp (fun p big pr => h p pr (fun mem => big.not_ge (bound mem)))
  · intro h p pr _
    exact (prime_index_cutoff y 0 K).mpr h p pr.pos pr

theorem cofinite_unbounded_prime_indices (y : ℕ) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∀ K : ℕ, ∃ n>K, n.Prime ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      y=3 ∨ y=4 := by
  constructor
  · intro h
    rcases (cofinite_prime_index_cutoff y (y+5) T finite).mp (fun p pr out => h p pr out _) with
      ⟨n,large,_,val⟩ | unit
    · have bound := Nat.le_fib_self (n:=n) (by omega)
      unfold lucasFibonacciSum at val
      omega
    · exact unit
  · intro h p pr _ K
    exact unit_hits h p pr.pos K

theorem cofinite_prime_values_at_prime_indices {y : ℕ} (pr : y.Prime) (T : Set ℕ) (finite : T.Finite) :
    (∀ p : ℕ, p.Prime → p∉T → ∃ n : ℕ, n.Prime ∧ lucasFibonacciSum n ≡ y [MOD p]) ↔
      y=3 ∨ ∃ n : ℕ, n.Prime ∧ lucasFibonacciSum n=y := by
  have ne : y≠4 := by rintro rfl;norm_num at pr
  have pos (n : ℕ) (h : n.Prime) := h.pos
  have eq := cofinite_prime_index_cutoff y 0 T finite
  constructor
  · intro h
    rcases eq.mp (by
      intro p hp out
      obtain ⟨n,hn,hit⟩ := h p hp out
      exact ⟨n,pos n hn,hn,hit⟩) with ⟨n,_,hn,val⟩ | unit
    · exact Or.inr ⟨n,hn,val⟩
    · tauto
  · intro h p hp out
    rcases h with three|⟨n,hn,val⟩
    · obtain ⟨m,_,hm,hit⟩ := unit_hits (Or.inl three) p hp.pos 0
      exact ⟨m,hm,hit⟩
    · exact ⟨n,hn,val ▸ Nat.ModEq.refl _⟩

#print axioms prime_index_cutoff
#print axioms cofinite_prime_index_cutoff
#print axioms cofinite_unbounded_prime_indices
#print axioms cofinite_prime_values_at_prime_indices
end Arxiv.«2211.10788».PrimeIndexSeparation
