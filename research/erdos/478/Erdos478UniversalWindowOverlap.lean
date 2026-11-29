import Erdos478MixedDenominatorMatchBounds

/-! # Pair intersections for all denominators, at both the full and trimmed windows -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients RationalWindow
variable {p ℓ v Q H : ℕ} [Fact p.Prime] {a b : Anchor ℓ v p} {c e : ZMod p}

theorem mixed_intersections (good : ¬Hit 1 0 p Q H) (qa : a.q≤Q) (qb : b.q≤Q)
    {L h M k : ℕ} (hH : h≤H) (kH : k≤H) (va : a.s+h<p) (vb : b.s+k<p)
    (hc : c≠0) (apart : a≠b ∨ c≠e) :
    let C := (window a c L h ∩ window b e M k).card
    C≤3 ∧ (Shared a b ∨ 0<L ∨ 0<M → C≤2) ∧ (¬Shared a b → 0<L → 0<M → C≤1) := by
  let C := (window a c L h ∩ window b e M k).card
  have get {n : ℕ} (enough : n≤C) := extract_matches a b c e L h M k enough
  have ok {n : ℕ} (T : Matches a b c e L h M k n) : T.Coherent := T.agree good qa qb hH kH va vb hc
  have cap (s : Shared a b) : C≤2 := by
    by_contra! high
    obtain ⟨T⟩ := get (by omega : 3≤C)
    exact T.no_three_shared (ok T) s apart va
  refine ⟨?_,?_,?_⟩
  · by_cases s : Shared a b
    · exact (cap s).trans (by decide)
    · change C≤3
      by_contra! high
      obtain ⟨T⟩ := get (by omega : 4≤C)
      exact T.no_four_disjoint (ok T) s
  · intro support
    by_cases s : Shared a b
    · exact cap s
    · change C≤2
      by_contra! high
      obtain ⟨T⟩ := get (by omega : 3≤C)
      exact T.no_three_one_tail (ok T) s (support.resolve_left s)
  · intro disjoint l r
    change C≤1
    by_contra! high
    obtain ⟨T⟩ := get (by omega : 2≤C)
    exact T.no_two_both_tails (ok T) disjoint l r

theorem full_overlap (good : ¬Hit 1 0 p Q H) (qa : a.q≤Q) (qb : b.q≤Q)
    {h k : ℕ} (hH : h≤H) (kH : k≤H) (va : a.s+h<p) (vb : b.s+k<p)
    (hc : c≠0) (apart : a≠b ∨ c≠e) : (a.scaled h c ∩ b.scaled k e).card≤3 := by
  rw [←window_zero,←window_zero]
  exact (mixed_intersections good qa qb hH kH va vb hc apart).1

#print axioms mixed_intersections
#print axioms full_overlap
end Erdos478.RisingOverlaps
