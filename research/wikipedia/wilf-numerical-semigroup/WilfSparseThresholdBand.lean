import WilfSparseLevels

/-! Additive closure for residue thresholds whose positive levels are in a short interval. -/

set_option pp.fullNames true

namespace WilfNumericalSemigroupConjecture.SparseDefect

open Finset AddSubmonoid
open scoped Classical

/-- The levels in each nonzero residue fit between two bounds. Their pairwise sums reach the largest level. -/
structure Band (m : ℕ) where
  pos : 0 < m
  low : ℕ
  high : ℕ
  low_two : 2 ≤ low
  separated : high ≤ low+low
  height : Fin m → ℕ
  at_zero : ∀ i : Fin m,i.val=0 → height i=0
  bounds : ∀ i : Fin m,i.val≠0 → low ≤ height i ∧ height i ≤ high

namespace Band

variable {m : ℕ} (b : Band m)

def accepts (x : ℕ) : Prop := b.height (residue b.pos x) ≤ x/m

theorem accepts_multiple {x : ℕ} (h : m∣x) : b.accepts x := by
  unfold accepts
  rw [b.at_zero _ (Nat.mod_eq_zero_of_dvd h)]
  exact Nat.zero_le _

theorem accepts_high {x : ℕ} (h : m*b.high ≤ x) : b.accepts x := by
  by_cases hd : m∣x
  · exact b.accepts_multiple hd
  · have hne : (residue b.pos x).val≠0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
    exact ((b.bounds _ hne).2).trans ((Nat.le_div_iff_mul_le b.pos).mpr (by simpa [mul_comm] using h))

theorem large_nonmultiple {x : ℕ} (hx : b.accepts x) (h : ¬m∣x) : m*b.low ≤ x := by
  have hn : (residue b.pos x).val≠0 := fun h' => h (Nat.dvd_of_mod_eq_zero h')
  have hq := ((b.bounds _ hn).1).trans hx
  exact (Nat.mul_le_mul_left m hq).trans (Nat.mul_div_le x m)

theorem add_multiple {x y : ℕ} (hx : b.accepts x) (hy : m∣y) : b.accepts (x+y) := by
  have he : residue b.pos (x+y)=residue b.pos x := by
    apply Fin.ext
    simp [residue,Nat.add_mod,Nat.mod_eq_zero_of_dvd hy]
  unfold accepts
  rw [he]
  exact hx.trans (Nat.div_le_div_right (Nat.le_add_right x y))

theorem add_accepts {x y : ℕ} (hx : b.accepts x) (hy : b.accepts y) : b.accepts (x+y) := by
  by_cases hm : m∣x
  · rw [Nat.add_comm]
    exact b.add_multiple hy hm
  by_cases hn : m∣y
  · exact b.add_multiple hx hn
  apply b.accepts_high
  have hb := Nat.mul_le_mul_left m b.separated
  rw [Nat.mul_add] at hb
  exact hb.trans (Nat.add_le_add (b.large_nonmultiple hx hm) (b.large_nonmultiple hy hn))

def semigroup : AddSubmonoid ℕ where
  carrier := b.accepts
  zero_mem' := b.accepts_multiple (dvd_zero m)
  add_mem' := b.add_accepts

theorem numerical : IsNumericalSemigroup b.semigroup := by
  apply (Set.finite_lt_nat (m*b.high)).subset
  intro x hx
  exact Nat.lt_of_not_ge (fun h => hx (b.accepts_high h))

theorem m_mem : m∈b.semigroup := b.accepts_multiple (dvd_refl _)

theorem point_mem (q : ℕ) (i : Fin m) :
    point m q i.val∈b.semigroup ↔ b.height i ≤ q := by
  change b.height (residue b.pos (point m q i.val)) ≤ point m q i.val/m ↔ _
  rw [point_residue b.pos,point_div b.pos]

theorem level_eq (i : Fin m) : level b.numerical b.pos i=b.height i := by
  apply le_antisymm
  · exact (level_le_iff b.numerical b.pos b.m_mem i _).mpr ((b.point_mem _ i).mpr le_rfl)
  · exact (b.point_mem _ i).mp (level_mem b.numerical b.pos i)

theorem least_positive {x : ℕ} (hp : 0 < x) (hx : x∈b.semigroup) : m ≤ x := by
  by_cases hm : m∣x
  · exact Nat.le_of_dvd hp hm
  · exact (Nat.le_mul_of_pos_right m (by have := b.low_two; omega)).trans (b.large_nonmultiple hx hm)

#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Band.numerical
#print axioms WilfNumericalSemigroupConjecture.SparseDefect.Band.level_eq

end Band

end WilfNumericalSemigroupConjecture.SparseDefect
