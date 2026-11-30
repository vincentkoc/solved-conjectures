import Green39NearPeriodAddition

/-! # Finding an inverse-theorem scale among iterated doubles of effective periods -/

open Finset Green39NearPeriodAddition Green39TemplateLossProfile
open scoped Classical Pointwise

namespace Green39SmallPeriodDoublings

noncomputable def iter {p : ℕ} (H : Finset (ZMod p)) : ℕ → Finset (ZMod p)
  | 0 => H
  | j+1 => iter H j + iter H j

theorem contained {p : ℕ} [NeZero p] (T : Finset (ZMod p)) (L j : ℕ) :
    iter (near T L) j ⊆ near T (2^j*L) := by
  induction j with
  | zero => simp [iter]
  | succ j ih =>
      calc
        _ ⊆ near T (2^j*L) + near T (2^j*L) := add_subset_add ih ih
        _ ⊆ near T (2*(2^j*L)) := by
          intro z hz
          obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
          have l : defect T a < 2^j*L := (mem_filter.mp ha).2
          have r : defect T b < 2^j*L := (mem_filter.mp hb).2
          have both := Green39NearPeriodAddition.triangle T a b
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        _ = _ := congrArg (near T) (by rw [pow_succ]; ring)

theorem size {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (L j : ℕ)
    (room : 2*(2^j*L) ≤ T.card) (fit : 2*T.card ≤ p) :
    (iter (near T L) j).card ≤ 4*(2^j*L) := by
  let t := 2^j*L
  have b := volume hp T t room fit
  have sub := card_le_card (contained T L j)
  change _ ≤ (near T t).card at sub
  change _ ≤ 4*t
  by_contra! bad
  have h := Nat.mul_le_mul_right (t+1) (show 4*t+1 ≤ (near T t).card by omega)
  nlinarith only [h,b]

theorem increasing {p : ℕ} (H : Finset (ZMod p)) (hz : 0∈H) (j : ℕ) : H ⊆ iter H j := by
  induction j with
  | zero => exact Subset.rfl
  | succ j ih =>
    intro x hx
    exact mem_add.mpr ⟨x,ih hx,0,ih hz,add_zero _⟩

/-- If all the first N doublings exceed 2.04, the normalized cardinality grows
by at least one fiftieth of the initial size at every step. -/
theorem select (u : ℕ → ℕ) {N : ℕ} (budget : 50*u N < (50+N)*2^N*u 0) :
    ∃ j < N, 25*u (j+1) ≤ 51*u j := by
  by_contra! fail
  have grow (j : ℕ) (hj : j ≤ N) :
      2^j*u 0 ≤ u j ∧ (50+j)*2^j*u 0 ≤ 50*u j := by
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨base, excess⟩ := ih (by omega)
      have step := fail j (by omega)
      rw [pow_succ]
      constructor <;> nlinarith only [base,excess,step]
  exact budget.not_ge (grow N le_rfl).2

#print axioms size
#print axioms select
#print axioms increasing

end Green39SmallPeriodDoublings
