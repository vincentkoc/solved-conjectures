import Mathlib

/-! # A limsup bound for a recursion on shorter lengths

This is the scalar recurrence lemma used in the covering-code bounds of
Krivelevich, Sudakov and Vu and Shapiro.
-/

open Filter Topology Finset

namespace Green40ContractiveLengthRecursion

theorem contraction {S A B : ℕ → ℝ} {t : ℕ → ℕ} {a b : ℝ}
    (pos : ∀ n, 0 ≤ S n) (bp : ∀ n, 0 ≤ B n) (hb0 : 0 ≤ b) (hb1 : b<1)
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b))
    (up : Tendsto t atTop atTop) (down : ∀ᶠ n in atTop, t n<n)
    (rec : ∀ᶠ n in atTop, S n ≤ A n+B n*S (t n)) :
    (∃ M : ℝ, ∀ n, S n ≤ M) ∧ limsup S atTop ≤ a/(1-b) := by
  let q := (1+b)/2
  have bq : b<q := by dsimp [q]; linarith
  have q1 : q<1 := by dsimp [q]; linarith
  have aq : a < |a| + 1 := by linarith [le_abs_self a]
  obtain ⟨N,tail⟩ := eventually_atTop.mp
    (down.and (rec.and ((ha.eventually_lt_const aq).and (hb.eventually_lt_const bq))))
  let M := max (∑ i ∈ range N, S i) ((|a|+1)/(1-q))
  have room : |a|+1 ≤ M*(1-q) := (div_le_iff₀ (sub_pos.mpr q1)).mp (le_max_right ..)
  have bound (n : ℕ) : S n ≤ M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n<N
      · exact (single_le_sum (fun i _ => pos i) (mem_range.mpr hn)).trans (le_max_left ..)
      · obtain ⟨small,r,first,second⟩ := tail n (by omega)
        calc
          S n ≤ A n+B n*S (t n) := r
          _ ≤ |a|+1+q*M := add_le_add first.le (mul_le_mul second.le (ih _ small) (pos _) (hb0.trans bq.le))
          _ ≤ M := by linarith
  refine ⟨⟨M,bound⟩,?_⟩
  let L := limsup S atTop
  have cap : atTop.IsBoundedUnder (·≤·) S := isBoundedUnder_of_eventually_le (Eventually.of_forall bound)
  have low := isCoboundedUnder_le_of_le atTop pos
  have step (e : ℝ) (he : 0<e) : L ≤ a+b*(L+e) := by
    have near : ∀ᶠ n in atTop, S n < L+e :=
      eventually_lt_of_limsup_lt (lt_add_of_pos_right _ he) cap
    have major : ∀ᶠ n in atTop, S n ≤ A n+B n*(L+e) := by
      filter_upwards [rec,up.eventually near] with n r tnear
      exact r.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left tnear.le (bp n)))
    have lim := ha.add (hb.mul_const (L+e))
    exact (limsup_le_limsup major low lim.isBoundedUnder_le).trans_eq lim.limsup_eq
  have fixed : L ≤ a+b*L := by
    by_contra! bad
    let e := (L-(a+b*L))/(2*(b+1))
    have epos : 0<e := div_pos (sub_pos.mpr bad) (by positivity)
    have eq : e*(2*(b+1))=L-(a+b*L) := div_mul_cancel₀ _ (by positivity)
    nlinarith [step e epos]
  exact (le_div_iff₀ (sub_pos.mpr hb1)).mpr (by change L*(1-b) ≤ a; linarith)

#print axioms contraction

end Green40ContractiveLengthRecursion
