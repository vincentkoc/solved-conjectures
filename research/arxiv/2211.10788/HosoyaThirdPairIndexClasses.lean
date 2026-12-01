import NeighboringLucasFibonacciPrimes

/-! The simultaneous-prime question at a common index, after six prime divisors are tested. -/
namespace Arxiv.«2211.10788».NeighboringPrimeIndex

def permitted (n : ℕ) : Prop := n%360∈([0,90,270]:List ℕ)
instance (n : ℕ) : Decidable (permitted n) := by unfold permitted; infer_instance

theorem fib_returns (m : ℕ) : Nat.fib (m+720) ≡ Nat.fib m [MOD 722190] := by
  induction m using Nat.twoStepInduction with
  | zero => rw [←Nat.fastFib_eq,←Nat.fastFib_eq 0]; decide +kernel
  | one => rw [←Nat.fastFib_eq,←Nat.fastFib_eq 1]; decide +kernel
  | more m h₀ h₁ =>
    rw [show m+2+720=(m+720)+2 by omega,Nat.fib_add_two (n:=m+720),Nat.fib_add_two (n:=m)]
    exact h₀.add h₁

theorem product_pair (m : ℕ) :
    lucasFibonacciSum (m+2)*lowerNeighborAtAddTwo m =
      (4*Nat.fib m+5*Nat.fib (m+1))*(3*Nat.fib m+2*Nat.fib (m+1)) := by
  simp only [lucasFibonacciSum,lowerNeighborAtAddTwo,Nat.fib_add_two]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem residue_table : ∀ m : Fin 720,
    ((4*Nat.fastFib m+5*Nat.fastFib (m.val+1))*(3*Nat.fastFib m+2*Nat.fastFib (m.val+1))).Coprime
      722190 ↔ permitted (m.val+2) := by decide +kernel

theorem product_coprime (m : ℕ) :
    (lucasFibonacciSum (m+2)*lowerNeighborAtAddTwo m).Coprime 722190 ↔ permitted (m+2) := by
  let f (k : ℕ) := ((4*Nat.fib k+5*Nat.fib (k+1))*(3*Nat.fib k+2*Nat.fib (k+1))).gcd 722190
  have per : Function.Periodic f 720 := by
    intro k
    apply Nat.ModEq.gcd_eq
    rw [show k+720+1=k+1+720 by omega]
    have a:=fib_returns k
    have b:=fib_returns (k+1)
    exact ((a.mul_left 4).add (b.mul_left 5)).mul ((a.mul_left 3).add (b.mul_left 2))
  have h:=per.map_mod_nat m
  rw [product_pair]
  change f m=1 ↔ _
  rw [←h]
  have t:=residue_table ⟨m%720,Nat.mod_lt _ (by decide)⟩
  simpa only [f,Nat.fastFib_eq,permitted,show (m%720+2)%360=(m+2)%360 by omega] using t

theorem prime_product_avoid {p : ℕ} (hp : p.Prime) (large : 181 < p) : p.Coprime 722190 := by
  have small (q : ℕ) (lo : 0<q) (hi : q≤181) : p.Coprime q :=
    hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt lo (by omega))
  change p.Coprime (42*5*19*181)
  simp only [Nat.coprime_mul_iff_right]
  exact ⟨⟨⟨small 42 (by decide) (by decide),small 5 (by decide) (by decide)⟩,
    small 19 (by decide) (by decide)⟩,small 181 (by decide) (by decide)⟩

theorem third_pair_iff {m : ℕ} (late : 6 < m+2) :
    (lucasFibonacciSum (m+2)).Prime ∧ (lowerNeighborAtAddTwo m).Prime ↔
      permitted (m+2) ∧ Nat.IsAlmostPrime 2 (11*Nat.fib (m+2)^2-1) := by
  constructor
  · intro h
    rcases (neighboring_primes_iff_semiprime m).mp h with e|⟨r,semi⟩
    · omega
    have hl : 12 ≤ m+2 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at r
      omega
    have hf : 144 ≤ Nat.fib (m+2) := Nat.fib_mono hl
    have hu : 181 < lucasFibonacciSum (m+2) := by unfold lucasFibonacciSum; omega
    have hv : 181 < lowerNeighborAtAddTwo m := by unfold lowerNeighborAtAddTwo; omega
    exact ⟨(product_coprime m).mp (Nat.coprime_mul_iff_left.mpr
      ⟨prime_product_avoid h.1 hu,prime_product_avoid h.2 hv⟩),semi⟩
  · rintro ⟨cl,semi⟩
    apply (neighboring_primes_iff_semiprime m).mpr
    apply Or.inr
    refine ⟨?_,semi⟩
    simp only [permitted,List.mem_cons,List.not_mem_nil,or_false] at cl
    simp only [Finset.mem_insert,Finset.mem_singleton]
    omega

theorem third_pair_index {m : ℕ} (late : 6 < m+2) (u : (lucasFibonacciSum (m+2)).Prime)
    (v : (lowerNeighborAtAddTwo m).Prime) : 90∣m+2 := by
  have h:=((third_pair_iff late).mp ⟨u,v⟩).1
  simp only [permitted,List.mem_cons,List.not_mem_nil,or_false] at h
  omega

theorem pairs_away_from_five (m : ℕ) (away : ¬5∣m+2) :
    (lucasFibonacciSum (m+2)).Prime ∧ (lowerNeighborAtAddTwo m).Prime ↔ m+2=2 ∨ m+2=6 := by
  by_cases late : 6 < m+2
  · constructor
    · rintro ⟨u,v⟩
      exact (away (dvd_trans (by decide : 5∣90) (third_pair_index late u v))).elim
    · omega
  · have le : m ≤ 4 := by omega
    interval_cases m <;> decide +kernel

#print axioms pairs_away_from_five
#print axioms product_coprime
#print axioms third_pair_iff
#print axioms third_pair_index
end Arxiv.«2211.10788».NeighboringPrimeIndex
