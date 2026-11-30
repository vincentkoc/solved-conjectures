import Green51BinomialPlaneCountTails
import Mathlib.Data.Nat.Choose.Bounds

/-! # The binomial point mass at its integer mean -/

open scoped Pointwise

namespace Green51ConditionalPlaneRanks
open Finset
open scoped Classical

noncomputable def atom (m j : ℕ) (q : ℝ) :=
  (m.choose j : ℝ) * q^j * (1-q)^(m-j)

theorem atom_step {m j : ℕ} (room : j< m) (q : ℝ) :
    atom m (j+1) q * ((j+1:ℕ):ℝ) * (1-q) =
      atom m j q * (m-j:ℕ) * q := by
  have h : (m.choose (j+1):ℝ)*(j+1:ℕ)=(m.choose j:ℝ)*(m-j:ℕ) := by
    exact_mod_cast Nat.choose_succ_right_eq m j
  have e : m-j=m-(j+1)+1 := by omega
  unfold atom
  rw [show (1-q)^(m-j)=(1-q)^(m-(j+1))*(1-q) by rw [e,pow_succ],pow_succ q]
  linear_combination q^j*q*(1-q)^(m-(j+1))*(1-q)*h

theorem integer_mode {m k : ℕ} {q : ℝ} (lo : 0≤q) (hi : q<1)
    (mean : (m:ℝ)*q=k) (cap : k≤ m) (j : ℕ) : atom m j q ≤ atom m k q := by
  have pos (i : ℕ) : 0<((i+1:ℕ):ℝ)*(1-q) := by positivity
  have nn (i : ℕ) : 0≤atom m i q := by unfold atom; positivity
  have cmp (i : ℕ) (h : i< m) :
      atom m (i+1) q * (((i+1:ℕ):ℝ)*(1-q)) =
        atom m i q * (((m:ℝ)-i)*q) := by
    simpa [Nat.cast_sub h.le,mul_assoc] using atom_step h q
  have left (i : ℕ) (h : i<k) : atom m i q ≤ atom m (i+1) q := by
    apply le_of_mul_le_mul_right _ (pos i)
    rw [cmp i (by omega)]
    apply mul_le_mul_of_nonneg_left _ (nn i)
    push_cast
    have h' : (i:ℝ)+1≤k := by exact_mod_cast h
    nlinarith
  have right (i : ℕ) (h : k ≤ i) : atom m (i+1) q ≤ atom m i q := by
    by_cases live : i< m
    · apply le_of_mul_le_mul_right _ (pos i)
      rw [cmp i live]
      apply mul_le_mul_of_nonneg_left _ (nn i)
      push_cast
      have h' : (k:ℝ)≤ i := by exact_mod_cast h
      nlinarith
    · simp only [atom,Nat.choose_eq_zero_of_lt (by omega : m< i+1),Nat.cast_zero,zero_mul]
      exact nn i
  rcases le_total j k with h|h
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le h
    have aux : ∀ u≤b,atom m j q ≤ atom m (j+u) q := by
      intro u
      induction u with
      | zero => simp
      | succ u ih =>
        intro le
        exact (ih (by omega)).trans (left (j+u) (by omega))
    exact aux _ le_rfl
  · exact (antitoneOn_nat_Ici_of_succ_le (f:=fun j => atom m j q) right) (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h) h

end Green51ConditionalPlaneRanks

#print axioms Green51ConditionalPlaneRanks.atom_step
#print axioms Green51ConditionalPlaneRanks.integer_mode
