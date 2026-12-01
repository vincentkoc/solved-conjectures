import SubprimeThreeRunFirstDivisor

/-! A checked search for one run configuration applies to all its original cycles. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

def checkShape (a b c : ℕ) : Bool :=
  rootTest (slots a b c)

theorem slots_length (a b c : ℕ) : (slots a b c).length = a+b+c+6 := by
  simp [slots,runSlots]; omega

theorem slots_seen (a b c : ℕ) (i : Slot) : some i ∈ slots a b c := by
  fin_cases i <;> simp [slots,runSlots]

theorem shape_known {A B C : ℕ × ℕ} {a b c p q r s u v : ℕ}
    (ha : ActualRun A B a p q) (hb : ActualRun B C b r s) (hc : ActualRun C A c u v)
    (cop : A.1.Coprime A.2) (checked : checkShape a b c = true) :
    known (a+b+c+6) A = true := by
  let t := slots a b c
  let d := pack p q r s u v
  have hL : t.length = (a+2)+(b+2)+(c+2) := by rw [slots_length]; omega
  have len : t.length = a+b+c+6 := slots_length a b c
  have hword : readWord A t.length = t.map (entry d) := hL ▸ packed_word ha hb hc
  have ret : (step^[t.length]) A = A := by
    rw [hL,show a+2+(b+2)+(c+2)=(c+2)+((b+2)+(a+2)) by omega,
      Function.iterate_add_apply step (c+2) ((b+2)+(a+2)),
      Function.iterate_add_apply step (b+2) (a+2),ha.endpoint,hb.endpoint,hc.endpoint]
  have z : evalScore t d = 0 := by change score (t.map (entry d))=0; rw [← hword]; exact original_score ha.positive ret
  have ad (i : Slot) : allowed (d i) = true := by
    apply decide_eq_true
    fin_cases i
    · exact ha.first_allowed
    · exact ha.second_allowed
    · exact hb.first_allowed
    · exact hb.second_allowed
    · exact hc.first_allowed
    · exact hc.second_allowed
  have pos (i : Slot) : 0 < d i := by
    rcases of_decide_eq_true (ad i) with h | h
    · omega
    · exact h.1.pos
  have ht : 2 ≤ t.length := by omega
  have test := root_sound ht (slots_seen a b c) pos ad z checked
  exact len ▸ terminal_sound ha.positive cop hword ret test

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.shape_known
