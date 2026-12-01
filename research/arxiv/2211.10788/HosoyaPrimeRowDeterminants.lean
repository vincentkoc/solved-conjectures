import HosoyaRowPrimeScarcity

/-! Compare the counted entries directly to the determinant in the paper,
with its 1-based row and column convention. -/
namespace Arxiv.«2211.10788».DeterminantRows

theorem physical_determinant {r k : ℕ} (lo : 1≤k) (hi : k≤r) :
    (cell (k-1) (r-k):ℤ)=
      (Nat.fib (k+1):ℤ)*Nat.fib (r-k+2)-(Nat.fib k:ℤ)*Nat.fib (r-k+1) := by
  obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  have h (a b : ℕ) : (cell a b:ℤ)=
      (Nat.fib (a+2):ℤ)*Nat.fib (b+2)-(Nat.fib (a+1):ℤ)*Nat.fib (b+1) := by
    unfold cell
    rw [Nat.fib_add_two (n:=a),Nat.fib_add_two (n:=b)]
    push_cast
    ring
  exact h a (r-(a+1))

theorem paper_third_column (n : ℕ) :
    cell (3-1) (n+3-3)=lucasFibonacciSum n := by simpa using third_column n

#print axioms physical_determinant
#print axioms prime_row_sequence
end Arxiv.«2211.10788».DeterminantRows
