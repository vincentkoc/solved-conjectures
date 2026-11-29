import CunninghamJonesDyadicOrderExceptions
import CunninghamJonesCubicRank

/-! Rational rank bounds for reducible witnesses at shifted gcd four. -/
namespace CunninghamChain.JonesShiftedFour
open JonesCubicCurve
noncomputable section

/-- A later reducible Jones witness of shifted gcd four forces a second
independent point if either the cutoff or the parameter bound fails. -/
theorem rank_two_of_small_order {t B : ℕ} (later : 3<t) (odd : Odd t)
    (h : boundedFourth B (jonesConstant t)) (small : B≤10 ∨ (B+1)*(2*B-1)<t) :
    2 ≤ Module.rank ℤ curve.Point := by
  apply rank_of_later_parameter (t:=t) _ later
  refine ⟨later.le,odd,?_⟩
  rcases small with hi | lt
  · apply (cutoff_ten (B:=10) (by decide) (by decide)).mp
    obtain ⟨hm,j,hj,four,order,red⟩ := h
    exact ⟨hm,j,hj,four,order.trans hi,red⟩
  · by_contra! out
    exact lt.not_ge (dyadic_parameter_cap odd h out)

/-- Rank at most one classifies all fourth-order witnesses through cutoff ten
and all exceptions to the parameter cap at any cutoff. -/
theorem dyadic_exceptions_of_rank (low : Module.rank ℤ curve.Point ≤ 1)
    {t B : ℕ} (ht : 3≤t) (odd : Odd t) :
    (B≤10 → (boundedFourth B (jonesConstant t) ↔ t=3 ∧ 0<B)) ∧
    ((boundedFourth B (jonesConstant t) ∧ (B+1)*(2*B-1)<t) ↔ t=3 ∧ B=1) := by
  by_cases eq : t=3
  · subst t
    exact ⟨fun hi => dyadic_cutoff_ten ht odd hi (Or.inl (by decide)),
      dyadic_cap_exception ht odd (Or.inl (by decide))⟩
  · have noWitness (h : boundedFourth B (jonesConstant t))
        (small : B≤10 ∨ (B+1)*(2*B-1)<t) : False :=
      (by norm_num : ¬(2:Cardinal)≤1) ((rank_two_of_small_order (by omega) odd h small).trans low)
    exact ⟨fun hi => ⟨fun h => (noWitness h (Or.inl hi)).elim, fun r => (eq r.1).elim⟩,
      ⟨fun h => (noWitness h.1 (Or.inr h.2)).elim, fun r => (eq r.1).elim⟩⟩

#print axioms rank_two_of_small_order
#print axioms dyadic_exceptions_of_rank
end
end CunninghamChain.JonesShiftedFour
