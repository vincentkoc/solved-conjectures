import TernaryProgressionOrbit

/-! Fixed low digits and complete high blocks on each full progression period. -/
namespace Arxiv.«2107.12475».DigitFrequency

def block (a t u m : ℕ) (j : Fin (3^m)) : Fin (3^m) :=
  ⟨term a t u j / 3^(t+1) % 3^m, Nat.mod_lt _ (by positivity)⟩

theorem block_bijective (a t u m : ℕ) (hu : Nat.Coprime 3 u) :
    Function.Bijective (block a t u m) := by
  apply Finite.injective_iff_bijective.mp
  intro i j eq
  apply progression_injective a t u m hu
  have e := congrArg Fin.val eq
  change term a t u i / 3^(t+1) % 3^m = term a t u j / 3^(t+1) % 3^m at e
  have low := (fixed_low a t u i).symm.trans (fixed_low a t u j)
  change term a t u i % _ = term a t u j % _
  rw [show t+m+1=t+1+m by omega,pow_add,Nat.mod_mul,Nat.mod_mul,e,low]

def twos : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, n => (if n % 3 = 2 then 1 else 0) + twos k (n/3)

theorem twos_zero (k : ℕ) : twos k 0 = 0 := by
  induction k <;> simp_all [twos]

theorem twos_congr {k x y : ℕ} (h : x ≡ y [MOD 3^k]) : twos k x = twos k y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    have hp : 3^(k+1)=3*3^k := by rw [pow_succ,Nat.mul_comm]
    rw [hp] at h
    have lo := h.of_dvd (by simp : 3 ∣ 3*3^k)
    have e : x % (3*3^k) = y % (3*3^k) := h
    rw [Nat.mod_mul,Nat.mod_mul,lo] at e
    have hi : x/3 ≡ y/3 [MOD 3^k] := by
      change x/3 % 3^k = y/3 % 3^k
      omega
    change x % 3 = y % 3 at lo
    simp only [twos,lo,ih hi]

theorem twos_split (s k n : ℕ) :
    twos (s+k) n = twos s n + twos k (n/3^s) := by
  induction s generalizing n with
  | zero => simp [twos]
  | succ s ih =>
    rw [Nat.succ_add,twos,twos,ih,Nat.div_div_eq_div_mul,pow_succ, Nat.mul_comm 3 (3^s)]
    omega

theorem twos_le_original (k n : ℕ) : twos k n ≤ (Nat.digits 3 n).count 2 := by
  induction k generalizing n with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    by_cases hn : n=0
    · subst n; simp [twos_zero]
    · rw [Nat.digits_def' (by decide : 1<3) (Nat.pos_of_ne_zero hn),List.count_cons]
      by_cases he : n%3=2
      · simp [twos,he,ih, Nat.add_comm]
      · simp [twos,he,ih]

theorem count_block (a t u m : ℕ) (j : Fin (3^m)) :
    twos (t+1+m) (term a t u j) = twos (t+1) (2^a) + twos m (block a t u m j) := by
  rw [twos_split,←twos_congr (fixed_low a t u j)]
  apply congrArg (twos (t+1) (2^a) + ·)
  apply twos_congr
  exact Nat.mod_modEq .. |>.symm

#print axioms Arxiv.«2107.12475».DigitFrequency.block_bijective
#print axioms Arxiv.«2107.12475».DigitFrequency.twos_congr
#print axioms Arxiv.«2107.12475».DigitFrequency.twos_split
#print axioms Arxiv.«2107.12475».DigitFrequency.twos_le_original
#print axioms Arxiv.«2107.12475».DigitFrequency.count_block
end Arxiv.«2107.12475».DigitFrequency
