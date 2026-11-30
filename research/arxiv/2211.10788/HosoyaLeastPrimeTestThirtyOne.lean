import LucasFibonacciPrimeIndexPrimeModuli

/-! The least prime modulus which excludes 31 at every prime index. -/
namespace Arxiv.«2211.10788».PrimeIndexSeparation

theorem thirty_one_mod_seventy_one {n : ℕ} (prime : n.Prime) :
    ¬lucasFibonacciSum n ≡ 31 [MOD 71] := by
  let f := fun i : ℕ => lucasFibonacciSum i % 71
  have periodic : Function.Periodic f 70 := by
    intro i
    change lucasFibonacciSum (i+70) ≡ lucasFibonacciSum i [MOD 71]
    induction i using Nat.twoStepInduction with
    | zero => decide
    | one => decide
    | more i h₀ h₁ =>
      rw [show i+2+70=i+70+2 by omega,lucas_fibonacci_sum_recurrence,lucas_fibonacci_sum_recurrence (n:=i)]
      exact h₁.add h₀
  intro hit
  have red := periodic.nat_mul (n/70) (n%70)
  change f (n%70+n/70*70)=f (n%70) at red
  rw [Nat.mul_comm (n/70),Nat.mod_add_div] at red
  have classes : ∀ i : Fin 70, f i=31 → i.val=63 := by decide +kernel
  have eq := classes ⟨n%70,Nat.mod_lt _ (by decide)⟩ (red.symm.trans (show f n=31 from hit))
  change n%70=63 at eq
  have div : 7∣n := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have h := Nat.mod_mod_of_dvd n (by decide : 7∣70)
    rw [eq] at h
    omega
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) prime).mp div
  exact (by decide : ¬lucasFibonacciSum 7 ≡ 31 [MOD 71]) (same ▸ hit)

private def witness : ℕ → ℕ
  | 2 | 13 => 2
  | 3 | 17 => 17
  | 5 | 19 => 11
  | 7 => 31
  | 11 => 3
  | 23 => 41
  | 29 => 7
  | 31 => 23
  | 37 => 19
  | 41 => 73
  | 43 => 127
  | 47 => 89
  | 53 => 101
  | 59 => 109
  | 61 => 53
  | 67 => 157
  | _ => 0

theorem first_prime_excluding_thirty_one :
    IsLeast {p : ℕ | p.Prime ∧ ∀ n : ℕ, n.Prime → ¬lucasFibonacciSum n ≡ 31 [MOD p]} 71 := by
  refine ⟨⟨by decide,fun _ => thirty_one_mod_seventy_one⟩,?_⟩
  intro p h
  by_contra! small
  have tab : ∀ i : Fin 71, i.val.Prime →
      (witness i).Prime ∧ lucasFibonacciSum (witness i) ≡ 31 [MOD i.val] := by decide +kernel
  obtain ⟨pr,hit⟩ := tab ⟨p,small⟩ h.1
  exact h.2 _ pr hit

#print axioms thirty_one_mod_seventy_one
#print axioms first_prime_excluding_thirty_one
end Arxiv.«2211.10788».PrimeIndexSeparation
