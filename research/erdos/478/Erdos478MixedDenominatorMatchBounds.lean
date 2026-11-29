import Erdos478OrderedFactorialMatches

/-! # Bounds for compatible matches, including the two exceptional initial positions -/
namespace Erdos478.RisingOverlaps.Matches
open AnchorQuotients RationalWindow
variable {ℓ v p L h M k n : ℕ} {a b : Anchor ℓ v p} {c e : ZMod p}

def Coherent (T : Matches a b c e L h M k n) := ∀ i j : Fin n,
  Agree a b (T.left i) (T.left j) (T.right i) (T.right j)

theorem right_increases (T : Matches a b c e L h M k n) (ok : T.Coherent) (support : Shared a b) :
    StrictMono T.right := by
  intro i j ij
  rcases lt_trichotomy (T.right i) (T.right j) with lt|eq|gt
  · exact lt
  · exact (ij.ne (T.separate eq)).elim
  · exact (no_reverse_shared support (T.increasing ij) gt (ok i j)).elim

theorem right_decreases (T : Matches a b c e L h M k n) (ok : T.Coherent) (disjoint : ¬Shared a b) :
    StrictAnti T.right := by
  intro i j ij
  exact lt_of_not_ge fun le => disjoint (share_of_increase (T.increasing ij)
    (lt_of_le_of_ne le (fun eq => ij.ne (T.separate eq))) (ok i j))

theorem no_three_shared [Fact p.Prime] (T : Matches a b c e L h M k 3) (ok : T.Coherent)
    (support : Shared a b) (apart : a≠b ∨ c≠e) (va : a.s+h<p) : False := by
  have grow := T.right_increases ok support
  have u : (0:Fin 3)<1 := by decide
  have w : (1:Fin 3)<2 := by decide
  exact T.exclude_alignment apart va 0 (increasing_triple (T.increasing u) (T.increasing w) (grow u) (grow w)
    (ok 0 1) (ok 0 2))

theorem no_four_disjoint (T : Matches a b c e L h M k 4) (ok : T.Coherent) (disjoint : ¬Shared a b) : False := by
  have down := T.right_decreases ok disjoint
  have u := T.increasing (by decide : (0:Fin 4)<1)
  have w := down (by decide : (2:Fin 4)<3)
  exact no_reverse_tail (by omega) (by omega) (T.increasing (by decide : (1:Fin 4)<2))
    (down (by decide : (1:Fin 4)<2)) (ok 1 2)

theorem no_three_one_tail (T : Matches a b c e L h M k 3) (ok : T.Coherent)
    (disjoint : ¬Shared a b) (trim : 0<L ∨ 0<M) : False := by
  have down := T.right_decreases ok disjoint
  have u : (0:Fin 3)<1 := by decide
  have w : (1:Fin 3)<2 := by decide
  rcases trim with l|r
  · have last := down w
    exact no_reverse_tail (l.trans_le (T.left_bounds 0).1) (by omega) (T.increasing u) (down u) (ok 0 1)
  · have first := T.increasing u
    exact no_reverse_tail (by omega) (r.trans_le (T.right_bounds 2).1) (T.increasing w) (down w) (ok 1 2)

theorem no_two_both_tails (T : Matches a b c e L h M k 2) (ok : T.Coherent)
    (disjoint : ¬Shared a b) (l : 0<L) (r : 0<M) : False := by
  have u : (0:Fin 2)<1 := by decide
  exact no_reverse_tail (l.trans_le (T.left_bounds 0).1) (r.trans_le (T.right_bounds 1).1)
    (T.increasing u) (T.right_decreases ok disjoint u) (ok 0 1)

#print axioms no_three_shared
#print axioms no_four_disjoint
#print axioms no_three_one_tail
#print axioms no_two_both_tails
end Erdos478.RisingOverlaps.Matches
