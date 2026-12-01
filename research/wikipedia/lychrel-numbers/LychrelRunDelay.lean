import LychrelDecimalColumns
import LychrelFacingNines

/-! A persistent run of opposing nines delays palindromes in the original decimal iteration. -/
namespace LychrelNumbers.NineRuns

private theorem reverse_bound (n : ℕ) : rev10 n < 10^(width n) := by
  unfold rev10 width
  rw [← List.length_reverse (as := Nat.digits 10 n)]
  exact Nat.ofDigits_lt_base_pow_length (by decide) fun _ hx =>
    Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hx)

theorem final_carry (n : ℕ) : lychrelStep n / 10^(width n) = (columns n).carry (width n) := by
  change (n+rev10 n) / 10^(width n) = incoming n (rev10 n) (width n)
  rw [quotient_add,Nat.div_eq_of_lt (reverse_bound _),Nat.div_eq_of_lt (show n < 10^(width n) from Nat.lt_base_pow_length_digits (by decide))]
  simp

theorem width_step (n : ℕ) : width (lychrelStep n) = width n + (columns n).carry (width n) := by
  have lo : width n ≤ width (lychrelStep n) :=
    Nat.le_length_digits_le (b:=10) _ _ (Nat.le_add_right n _)
  have rev := reverse_bound n
  have nn : n < 10^(width n) := Nat.lt_base_pow_length_digits (by decide)
  have hi : lychrelStep n < 10^(width n+1) := by unfold lychrelStep; rw [pow_succ]; omega
  have up : width (lychrelStep n) ≤ width n+1 := (Nat.digits_length_le_iff (by decide : 1<10) _).mpr hi
  have c := (columns n).carry_le (width n) (by omega)
  have q := final_carry n
  have iff_small : width (lychrelStep n) ≤ width n ↔ lychrelStep n < 10^(width n) :=
    Nat.digits_length_le_iff (by decide : 1<10) _
  have pos : 0 < 10^(width n) := by positivity
  have hz : lychrelStep n / 10^(width n) = 0 ↔ lychrelStep n < 10^(width n) :=
    Nat.div_eq_zero_iff_lt pos
  omega

private theorem palindrome_digits {m i : ℕ} (h : IsPalindrome10 m) (hi : i < width m) :
    digit m i = digit m (width m-1-i) := by
  have hr := digit_reverse hi
  rwa [show rev10 m=m from h] at hr

theorem obstructs_step {n i : ℕ} (hi : i < width n)
    (large : 11 < (columns n).sum i) : ¬ IsPalindrome10 (lychrelStep n) := by
  intro pal
  let C := columns n
  have e := C.carry_le (width n) (by omega)
  have w : width (lychrelStep n) = width n + C.carry (width n) := width_step n
  rcases show C.carry (width n)=0 ∨ C.carry (width n)=1 by omega with short | long
  · rw [short,Nat.add_zero] at w
    have sym (j : ℕ) (hj : j < width n) : C.out j = C.out (width n-1-j) := by
      simp only [C,output_digit]
      rw [← w]
      exact palindrome_digits pal (w.symm ▸ hj)
    have := short_palindrome C short sym hi
    change 11 < C.sum i at large
    omega
  · rw [long] at w
    have top : digit (lychrelStep n) (width n) = 1 := by
      change lychrelStep n / 10^(width n) % 10 = 1
      rw [final_carry]
      change C.carry (width n) % 10 = 1
      simp [long]
    have h0 : C.out 0 = 1 := by
      have eq := palindrome_digits (i:=0) pal (by omega)
      rw [w] at eq
      simpa [C,output_digit,top] using eq.trans (by simpa using top)
    have sym (j : ℕ) (hj : 0 < j) (hd : j < width n) : C.out j = C.out (width n-j) := by
      have hp := palindrome_digits (i:=j) pal (by omega)
      rw [w] at hp
      simpa [C,output_digit] using hp
    have := long_palindrome C long h0 sym hi
    change 11 < C.sum i at large
    omega

def Run (n a b : ℕ) : Prop := b ≤ width n ∧ ∀ i, a ≤ i → i < b →
  digit n i = 9 ∧ digit n (width n-1-i) = 9

private theorem run_sum {n a b : ℕ} (h : Run n a b) {i : ℕ} (ha : a ≤ i) (hb : i < b) :
    (columns n).sum i = 18 := by
  obtain ⟨l,r⟩ := h.2 i ha hb
  change digit n i + digit (rev10 n) i = 18
  rw [digit_reverse (hb.trans_le h.1),l,r]

theorem run_step {n a b : ℕ} (h : Run n a b) : Run (lychrelStep n) (a+1) (b-1) := by
  have w := width_step n
  refine ⟨by have := h.1; omega,?_⟩
  intro i ha hb
  have e := (columns n).carry_le (width n) (by omega)
  have p := facing_nines_persist (columns n) e h.1 (fun _ => run_sum h)
    (j:=i) (by omega) (by omega)
  simpa only [output_digit,← w] using p

theorem original_delay {n a b k : ℕ} (h : Run n a b) (space : a+2*k < b) :
    ¬ IsPalindrome10 (lychrelStep^[k+1] n) := by
  induction k generalizing n a b with
  | zero =>
    have hab : a < b := by omega
    have s := run_sum h (le_refl a) hab
    exact obstructs_step (hab.trans_le h.1) (by omega)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    apply ih (run_step h)
    omega

#print axioms LychrelNumbers.NineRuns.width_step
#print axioms LychrelNumbers.NineRuns.obstructs_step
#print axioms LychrelNumbers.NineRuns.run_step
#print axioms LychrelNumbers.NineRuns.original_delay
end LychrelNumbers.NineRuns
