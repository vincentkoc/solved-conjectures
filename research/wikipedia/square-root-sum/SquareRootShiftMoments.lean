import SquareRootShiftRemainder

/-! The Taylor error of a translated list is bounded using its common offset width. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real

def moment (l : List ℕ) (j : ℕ) : ℕ := (l.map (fun m => m^j)).sum

noncomputable def normalized (l : List ℕ) (T : ℝ) : ℝ :=
  (l.map (fun m => (1 + (m:ℝ)/T)^(1/2:ℝ))).sum

noncomputable def expansion (l : List ℕ) (n : ℕ) (T : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (n+1), coeff j * ((moment l j : ℝ)/T^j)

theorem expansion_cons (m : ℕ) (l : List ℕ) (n : ℕ) (T : ℝ) :
    expansion (m::l) n T = seriesPart n ((m:ℝ)/T) + expansion l n T := by
  unfold expansion seriesPart
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  change coeff j * (↑(m^j + moment l j)/T^j) = _
  rw [Nat.cast_add, Nat.cast_pow, add_div, mul_add, div_pow]

theorem list_remainder (l : List ℕ) (n : ℕ) {T : ℝ} (hT : 0<T) {H : ℕ}
    (width : ∀ m ∈ l, m ≤ H) :
    |normalized l T - expansion l n T| ≤
      l.length * (|coeff (n+1)| * ((H:ℝ)/T)^(n+1)) := by
  induction l with
  | nil => simp [normalized,expansion,moment]
  | cons m l ih =>
    have hm := width m (List.mem_cons_self ..)
    have tail := ih (fun a ha => width a (List.mem_cons_of_mem _ ha))
    have head := remainder n (div_nonneg (Nat.cast_nonneg m) hT.le)
    have hh : |(1 + (m:ℝ)/T)^(1/2:ℝ) - seriesPart n ((m:ℝ)/T)| ≤
        |coeff (n+1)| * ((H:ℝ)/T)^(n+1) := by
      refine head.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (by exact_mod_cast hm) hT.le) _
    rw [expansion_cons]
    change |((1+(m:ℝ)/T)^(1/2:ℝ) + normalized l T) - (_+_)| ≤ _
    rw [add_sub_add_comm]
    calc
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := add_le_add hh tail
      _ = _ := by simp only [List.length_cons, Nat.cast_add_one]; ring

theorem coeff_decreases (n : ℕ) : |coeff (n+1)| ≤ |coeff n| := by
  rw [coeff_succ, abs_mul, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply (div_le_one (by positivity)).mpr
  rw [abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) n]

#print axioms PolyTime.RadicalShift.list_remainder
#print axioms PolyTime.RadicalShift.coeff_decreases

end PolyTime.RadicalShift
