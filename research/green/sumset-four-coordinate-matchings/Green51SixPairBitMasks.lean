import Green51PackedParityCounter

/-! # The six stars and fifteen second-best masks for matching parity on six sites -/

open scoped Pointwise

set_option maxRecDepth 200000
set_option maxHeartbeats 1500000

namespace Green51MatchingParityExtremum

def stars : List Mask := [4681, 5410, 8868, 10513, 17492, 18570]
def pairs : List Mask := [4794, 5585, 6415, 7780, 8791, 9532, 10722, 11913, 17356, 17575, 18553, 20242,
   29473, 29770, 30868]
def cheap : List Mask := [4681, 4683, 4685, 4697, 4713, 4778, 4794, 4809, 4937, 5410, 5411, 5414,
   5418, 5426, 5457, 5474, 5538, 5585, 5705, 5732, 5922, 6411, 6415, 6652,
   6729, 7458, 7780, 7831, 8789, 8791, 8868, 8869, 8870, 8876, 8884, 8932,
   9124, 9524, 9532, 9679, 9892, 10513, 10515, 10517, 10521, 10545, 10577, 10641,
   10658, 10722, 10889, 10916, 11025, 11537, 11898, 11913, 12873, 12964, 13089, 13602,
   14609, 17100, 17215, 17356, 17492, 17493, 17494, 17500, 17524, 17574, 17575, 17620,
   17748, 18004, 18521, 18553, 18570, 18571, 18574, 18586, 18602, 18634, 18826, 19082,
   19540, 19594, 19730, 20242, 20449, 21065, 21578, 21588, 21794, 22666, 25252, 25684,
   26762, 26772, 26897, 29473, 29650, 29770, 29881, 30823, 30868, 32524]

private def belowThree : TruthTable :=
  ~~~(allRows.overflow ||| allRows.fours ||| (allRows.twos &&& allRows.ones))
private def belowSix : TruthTable :=
  ~~~(allRows.overflow ||| (allRows.fours &&& allRows.twos))
private def belowSeven : TruthTable :=
  ~~~(allRows.overflow ||| (allRows.fours &&& allRows.twos &&& allRows.ones))

private theorem tests (u : Mask) :
    belowThree.getLsbD u.toNat = decide (value allRows u<3) ∧
    belowSix.getLsbD u.toNat = decide (value allRows u<6) ∧
    belowSeven.getLsbD u.toNat = decide (value allRows u<7) := by
  have small : u.toNat < width 15 := by rw [width_eq];exact u.isLt
  simp only [belowThree,belowSix,belowSeven,value,BitVec.getLsbD_not,BitVec.getLsbD_or,BitVec.getLsbD_and,
    decide_eq_true small,Bool.true_and]
  have logic (a b c d : Bool) :
      let n := if d then 8 else a.toNat+2*b.toNat+4*c.toNat
      (!(d || c || (b && a))) = decide (n<3) ∧ (!(d || (c && b))) = decide (n<6) ∧
        (!(d || (c && b && a))) = decide (n<7) := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  exact logic (allRows.ones.getLsbD _) (allRows.twos.getLsbD _)
    (allRows.fours.getLsbD _) (allRows.overflow.getLsbD _)

private theorem three_table : belowThree = memberTable stars := by decide +kernel
private theorem six_table : belowSix = memberTable (stars++pairs) := by decide +kernel
private theorem seven_table : belowSeven = memberTable cheap := by decide +kernel

theorem cheap_masks (u : Mask) :
    (cost u<3 → u∈stars) ∧ (cost u<6 → u∈stars ∨ u∈pairs) ∧ (cost u<7 → u∈cheap) := by
  obtain ⟨a,b,c⟩ := tests u
  rw [three_table,member_read,final_count] at a
  rw [six_table,member_read,final_count] at b
  rw [seven_table,member_read,final_count] at c
  constructor
  · intro h;change (cost u).toNat<3 at h
    exact of_decide_eq_true (a.trans (decide_eq_true (by omega)))
  constructor
  · intro h;change (cost u).toNat<6 at h
    exact List.mem_append.mp (of_decide_eq_true (b.trans (decide_eq_true (by omega))))
  · intro h;change (cost u).toNat<7 at h
    exact of_decide_eq_true (c.trans (decide_eq_true (by omega)))

theorem star_scores (u : Mask) (h : u∈stars) : cost u=0 := by
  have all : (stars.all (fun v => decide (cost v=0)))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp all) u h)

theorem pair_scores (u : Mask) (h : u∈pairs) : cost u=3 := by
  have all : (pairs.all (fun v => decide (cost v=3)))=true := by decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp all) u h)

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.cheap_masks
#print axioms Green51MatchingParityExtremum.star_scores
#print axioms Green51MatchingParityExtremum.pair_scores
