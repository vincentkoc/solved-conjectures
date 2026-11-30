import Green47CompletionDiscriminants
import Green47AffineQuadraticOutliers

/-! Simultaneous realization of the exact local deficit for a prescribed
finite set of nonsquares by a set of arbitrarily slow prescribed growth. -/

namespace Green47PrimeDeficitRealization

open Finset Filter Green47SparseSquareCompletion Green47SaturatedPrimeSquareSets
  Green47LocalSquareDeficit Green47CompletionDiscriminants Green47SaturatedResidueCounts
  Green47AffineQuadraticOutliers

theorem exact_profile {E : Finset ℕ} (ns : ∀ e∈E, ¬IsSquare e) {C : ℕ}
    {g : ℕ → ℕ} {A : Set ℕ} (ok : Complete E (period E) C g A)
    {p : ℕ} (pp : p.Prime) (odd : p≠2) (large : period E < p) (valid : C < p) :
    ((@squares p ⟨pp.ne_zero⟩) \ @allCells A p ⟨pp.ne_zero⟩).card=(negative E p).card-1 := by
  classical
  let : Fact p.Prime := ⟨pp⟩
  have lt (e : ℕ) (he : e∈E) : e < p :=
    (Nat.le_of_dvd (positive ns) ((dvd_mul_left e 4).trans (divisor he))).trans_lt large
  have inj : Set.InjOn (fun e : ℕ => (e:ZMod p)) (E:Set ℕ) := by
    intro x hx y hy eq
    simpa [ZMod.val_natCast_of_lt (lt x hx),ZMod.val_natCast_of_lt (lt y hy)] using congrArg ZMod.val eq
  have out := shape_away ok pp inj
  rw [←out]
  apply exact_missing odd _ (ok.cap p pp valid)
  · intro miss
    obtain ⟨x,hx,absent⟩ := not_subset.mp miss
    obtain ⟨nonzero,square⟩ := (mem_filter.mp hx).2
    obtain ⟨r,hr⟩ := square.exists_sq
    have rn : r≠0 := by rintro rfl; simp_all
    have unit : IsUnit (r.val:ZMod p) := by simpa using isUnit_iff_ne_zero.mpr rn
    have safe := ok.saturated p pp valid r.val ((ZMod.isUnit_iff_coprime ..).mp unit)
    exact safe.resolve_left (by simpa [←hr] using absent)
  · intro ne
    exact zero_away ns ok pp odd large (card_pos.mp (out ▸ card_pos.mpr ne))

theorem realize (E : Finset ℕ) (ns : ∀ e∈E, ¬IsSquare e) (g : ℕ → ℕ) (grow : Monotone g) :
    ∃ A : Set ℕ, localCondition A ∧ {a∈A | ¬IsSquare a}=(E:Set ℕ) ∧
      (∀ n, (A ∩ Set.Iic (g n)).ncard ≤ (insert 1 E).card+n) ∧
      ∀ᶠ p : ℕ in atTop, ∀ pp : p.Prime,
        ((@squares p ⟨pp.ne_zero⟩) \ @allCells A p ⟨pp.ne_zero⟩).card=(negative E p).card-1 := by
  classical
  obtain ⟨C,A,hC,ok⟩ := exists_complete E (period E) (positive ns) g grow
  refine ⟨A,?_,?_,ok.slow,?_⟩
  · filter_upwards [eventually_gt_atTop C] with p large pp
    have cap := ok.cap p pp large
    simpa only [allCells,←Set.ncard_eq_toFinset_card] using cap
  · ext a
    constructor
    · rintro ⟨ha,out⟩
      rcases ok.shape a ha with he|rfl|⟨q,_,_,rfl⟩
      · exact he
      · exact False.elim (out IsSquare.one)
      · exact False.elim (out (IsSquare.sq _))
    · intro he; exact ⟨ok.includes he,ns a he⟩
  · filter_upwards [eventually_gt_atTop C,eventually_gt_atTop 2] with p large odd pp
    exact exact_profile ns ok pp (by omega) (hC.trans_lt large) large

end Green47PrimeDeficitRealization

#print axioms Green47PrimeDeficitRealization.exact_profile
#print axioms Green47PrimeDeficitRealization.realize
