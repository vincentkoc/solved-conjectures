import Green51EvenCriticalCoverage

/-! # the even-dimensional probability from the finite incidence bound -/

open scoped Pointwise

open Finset Green51FibreBalance Green51EvenRelationCovers
open scoped Classical

namespace Green51CriticalCubicParity

theorem normalized_lower (q A n L C : ℕ) (qa : q ≤ A) (ap : 0 < A) (hn : 2 ≤ n)
    (count : L*((A-q)*A^(n-2)) ≤ C+L.choose 2*A^(n-2)) :
    ((L:ℝ)/A)*(1-(q:ℝ)/A)-((L:ℝ)/A)^2/2 ≤ (C:ℝ)/(A:ℝ)^n := by
  let X := (A:ℝ)^(n-2)
  have xp : 0 < X := pow_pos (by exact_mod_cast ap) _
  have apos : 0 < (A:ℝ) := by exact_mod_cast ap
  have comb : 2*L.choose 2 ≤ L*L := by
    rw [Nat.choose_two_right]
    have h := Nat.mul_le_mul_left L (Nat.sub_le L 1)
    omega
  have cr : 2*(L.choose 2:ℝ) ≤ (L:ℝ)*L := by exact_mod_cast comb
  have low : (L:ℝ)*(((A:ℝ)-q)*X) ≤ C+(L.choose 2:ℝ)*X := by
    dsimp [X]
    rw [←Nat.cast_sub qa]
    exact_mod_cast count
  have two : (A:ℝ)^n = X*A^2 := by
    change (A:ℝ)^n=(A:ℝ)^(n-2)*(A:ℝ)^2
    rw [←pow_add,Nat.sub_add_cancel hn]
  rw [two,le_div_iff₀ (mul_pos xp (sq_pos_of_pos apos))]
  have eq : ((L/A:ℝ)*(1-(q:ℝ)/A)-(L/A:ℝ)^2/2)*(X*(A:ℝ)^2) =
      (L*(A-q):ℝ)*X-(L:ℝ)^2*X/2 := by field_simp <;> ring
  rw [eq]
  nlinarith only [low,mul_le_mul_of_nonneg_right cr xp.le]

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem even_rate {m : ℕ} (hm : 2 ≤ m) (dim : Module.finrank F K=m) (ev : Even m)
    (z : I → K) (e : ℕ) (hn : 2 ≤ Fintype.card I) :
    let A : ℝ := Fintype.card (Kˣ×K)
    let L : ℝ := (2^(Fintype.card I-1)-Fintype.card I : ℕ)
    (L/A)*(1-(Fintype.card K:ℝ)/A)-(L/A)^2/2 ≤ coverProbability z e := by
  classical
  let A := Fintype.card (Kˣ×K)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have qa : Fintype.card K ≤ A := by
    dsimp [A]
    rw [Fintype.card_prod]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have b := normalized_lower _ A _ _ _ qa Fintype.card_pos hn (even_count hm dim ev z e i)
  unfold coverProbability
  rw [Fintype.card_fun,Nat.cast_pow]
  exact b

end Green51CriticalCubicParity

#print axioms Green51CriticalCubicParity.normalized_lower
#print axioms Green51CriticalCubicParity.even_rate
