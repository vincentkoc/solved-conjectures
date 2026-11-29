import HosoyaHalfFactorConics

/-! Exhausting the three possible cofactor classes at the small half indices. -/
namespace Arxiv.«2211.10788».HalfIndexOrder

private theorem small_table : ∀ t : Fin 17, ∀ upper : Bool, ∀ j : Fin 3,
    let f := halfIndexFactors upper (t.val+1)
    let n := f.1*f.2+1
    let p := (j.val+1)*f.2+1
    n<p^2 ∨ ¬p∣n ∨ (upper=true ∧ (t.val=1 ∨ t.val=7)) := by
  simp only [halfIndexFactors,Nat.fib_eq_fastFib]
  decide +kernel

theorem exceptional_small_candidate {m k : ℕ} (upper : Bool) (size : m<17) (kp : 0<k) (small : k<4)
    (hit : k*(halfIndexFactors upper (m+1)).2+1∣value upper m)
    (low : (k*(halfIndexFactors upper (m+1)).2+1)^2≤value upper m) :
    upper=true ∧ (m=1 ∨ m=7) := by
  have h := small_table ⟨m,size⟩ upper ⟨k-1,by omega⟩
  simp only [show k-1+1=k by omega,←value_factored] at h
  exact h.resolve_left (not_lt_of_ge low) |>.resolve_left (not_not.mpr hit)

theorem large_half_order {m : ℕ} (h : 17 ≤ m) (upper : Bool) :
    2039≤(halfIndexFactors upper (m+1)).2 := by
  have lower : 2039≤Nat.fib 18 := by rw [Nat.fib_eq_fastFib];decide +kernel
  exact (lower.trans (Nat.fib_mono (show 18 ≤ m+1 by omega))).trans (factor_bounds upper m).2.1

#print axioms exceptional_small_candidate
#print axioms large_half_order
end Arxiv.«2211.10788».HalfIndexOrder
