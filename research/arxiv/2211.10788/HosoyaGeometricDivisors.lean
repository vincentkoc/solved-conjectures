import LucasFibonacciPrimePowerLifts

/-! Prime valuations of a geometric divisor of a Hosoya progression. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
noncomputable section

private theorem upper_ne_zero (n : ℕ) : lucasFibonacciSum n≠0 := by
  have h := Nat.fib_pos.mpr (by omega : 0<n+2)
  unfold lucasFibonacciSum
  omega

/-- A prime-power nondivisor at the initial term recurs at arbitrarily large
indices in the same affine progression. -/
private theorem return_nondivisor {m r d : ℕ} [NeZero m] (miss : ¬m∣lucasFibonacciSum r)
    (bound : ℕ) : ∃ n, bound<n ∧ ¬m∣lucasFibonacciSum (r+d*n) := by
  let e := fibonacciStepRank m d
  have retn : 0<e ∧ m∣Nat.fib (d*e) := Nat.find_spec (p:=fun i => 0 < i ∧ m∣Nat.fib (d*i)) _
  let n := e*(bound+1)
  have large : bound<n := by dsimp [n]; nlinarith [retn.1]
  have dvd : d*e∣d*n := ⟨bound+1,by dsimp [n]; ring⟩
  exact ⟨n,large,fun h => miss (lucasFibonacciSum_dvd_shift_iff (retn.2.trans (Nat.fib_dvd _ _ dvd)) |>.mp h)⟩

/-- A sequence of natural divisors with a constant rational geometric ratio
has equal first two terms. No value of the ratio or integral-root assumption is needed. -/
theorem geometric_divisor_initial {r d : ℕ} {x : ℕ → ℕ}
    (dvd : ∀ n, x n∣lucasFibonacciSum (r+d*n))
    (geom : ∀ n, (x 0)^n*x n=x 0*(x 1)^n) : x 0=x 1 := by
  have nz (n : ℕ) : x n≠0 := fun z => upper_ne_zero _ (by simpa [z] using dvd n)
  have d0 : x 0∣lucasFibonacciSum r := by simpa using dvd 0
  apply Nat.eq_of_factorization_eq (nz 0) (nz 1)
  intro p
  by_cases prime : p.Prime
  · let H := (lucasFibonacciSum r).factorization p
    have low : (x 0).factorization p≤H :=
      (Nat.factorization_le_iff_dvd (nz 0) (upper_ne_zero _)).mpr d0 p
    let : NeZero (p^(H+1)) := ⟨pow_ne_zero _ prime.ne_zero⟩
    have miss : ¬p^(H+1)∣lucasFibonacciSum r := by
      rw [prime.pow_dvd_iff_le_factorization (upper_ne_zero _)]
      exact Nat.not_succ_le_self _
    obtain ⟨n,large,back⟩ := return_nondivisor (d:=d) miss H
    have cap : (x n).factorization p≤H := by
      by_contra! high
      exact back (((prime.pow_dvd_iff_le_factorization (nz n)).mpr high).trans (dvd n))
    have e := congrArg (fun z : ℕ => z.factorization p) (geom n)
    simp only [Nat.factorization_mul (pow_ne_zero _ (nz 0)) (nz n),
      Nat.factorization_mul (nz 0) (pow_ne_zero _ (nz 1)),Nat.factorization_pow,
      Finsupp.add_apply,Finsupp.smul_apply,smul_eq_mul] at e
    rcases lt_trichotomy ((x 0).factorization p) ((x 1).factorization p) with h|h|h
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h); nlinarith
    · exact h
    · have := Nat.mul_le_mul_left n (Nat.succ_le_of_lt h); nlinarith
  · simp [Nat.factorization_eq_zero_of_not_prime _ prime]

/-- A geometric integer factor is constant or alternates in sign. Its partner can be any integer sequence. -/
theorem signed_geometric_divisor {K : Type*} [Field K] [CharZero K] {r d : ℕ}
    {f g : ℕ → ℤ} {q : K}
    (geom : ∀ n, (f n:K)=(f 0:K)*q^n) (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ ∀ n, f n=f 0*ε^n := by
  have absprod (n : ℕ) : (f n).natAbs*(g n).natAbs=lucasFibonacciSum (r+d*n) := by
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using congrArg Int.natAbs (prod n)
  have dvd (n : ℕ) : (f n).natAbs∣lucasFibonacciSum (r+d*n) := ⟨_,(absprod n).symm⟩
  have power (n : ℕ) : (f 0).natAbs^n*(f n).natAbs=(f 0).natAbs*(f 1).natAbs^n := by
    have run : (f 0:K)^n*(f n:K)=(f 0:K)*(f 1:K)^n := by
      rw [geom n,geom 1,pow_one,mul_pow]; ring
    have z : (f 0)^n*f n=f 0*(f 1)^n := by exact_mod_cast run
    simpa only [Int.natAbs_mul,Int.natAbs_pow] using congrArg Int.natAbs z
  have first := geometric_divisor_initial dvd power
  have nz : (f 0:K)≠0 := by
    have z : f 0≠0 := by intro z; exact upper_ne_zero _ (by simpa [z] using (absprod 0).symm)
    exact_mod_cast z
  have sg : q=1 ∨ q= -1 := by
    have h := geom 1
    rw [pow_one] at h
    rcases Int.natAbs_eq_natAbs_iff.mp first with eq|eq
    · left; apply mul_left_cancel₀ nz
      rw [←h,eq,mul_one]
    · right; apply mul_left_cancel₀ nz
      have ne : (f 1:K)= -(f 0:K) := by exact_mod_cast (show f 1= -(f 0) by omega)
      rw [←h,ne,mul_neg_one]
  rcases sg with rfl|rfl
  · exact ⟨1,Or.inl rfl,fun n => by simpa using (show f n=f 0 by exact_mod_cast (by simpa using geom n : (f n:K)=(f 0:K)))⟩
  · refine ⟨-1,Or.inr rfl,fun n => ?_⟩
    exact_mod_cast geom n

#print axioms geometric_divisor_initial
#print axioms signed_geometric_divisor
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
