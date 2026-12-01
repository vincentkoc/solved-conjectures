import SubprimeThreeRunCuts
import SubprimeThreeRunTemplate
import SubprimeCycleActualWord

/-! Read the six node divisors from the original step and recover its integer return equation. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun CycleHeight

def readWord (P : ℕ × ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => used ((step^[n]) P) :: readWord P n

theorem word_add (P : ℕ × ℕ) (a b : ℕ) :
    readWord P (a+b) = readWord ((step^[a]) P) b ++ readWord P a := by
  induction b with
  | zero => simp [readWord]
  | succ b ih =>
    rw [Nat.add_succ,readWord,ih,readWord,List.cons_append]
    rw [Nat.add_comm a b,Function.iterate_add_apply]

theorem word_segment {A B : ℕ × ℕ} {n p q : ℕ} (h : ActualRun A B n p q) :
    readWord A (n+2) = List.replicate n 2 ++ [q,p] := by
  have aux (j : ℕ) (hj : j ≤ n) :
      readWord A (j+2) = List.replicate j 2 ++ [q,p] := by
    induction j with
    | zero =>
      change [used (step A),used A] = [q,p]
      rw [h.first_divisor,h.second_divisor]
    | succ j ih =>
      change used ((step^[j+2]) A)::readWord A (j+2) = _
      rw [h.averaged j (by omega),ih (by omega),List.replicate_succ,List.cons_append]
  exact aux n le_rfl

def pack (p q r s u v : ℕ) : Divisors := ![p,q,r,s,u,v]

theorem packed_word {A B C : ℕ × ℕ} {a b c p q r s u v : ℕ}
    (ha : ActualRun A B a p q) (hb : ActualRun B C b r s) (hc : ActualRun C A c u v) :
    readWord A ((a+2)+(b+2)+(c+2)) = (slots a b c).map (entry (pack p q r s u v)) := by
  have hAB : (step^[(a+2)+(b+2)]) A = C := by
    rw [Nat.add_comm,Function.iterate_add_apply,ha.endpoint,hb.endpoint]
  rw [word_add A ((a+2)+(b+2)) (c+2),hAB,word_segment hc,word_add A (a+2) (b+2),
    ha.endpoint,word_segment hb,word_segment ha]
  simp [slots,runSlots,entry,pack,List.append_assoc]

theorem history_read {L n : ℕ} (h : n ≤ L) (A : ℕ × ℕ) :
    (history L n h).map (fun i => actualDivisor A i.val) = readWord A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change actualDivisor A n :: _ = used ((step^[n]) A)::_
    rw [ih (by omega)]
    rfl

theorem original_matrix {A : ℕ × ℕ} (hp : PositiveState A) {L : ℕ}
    (ret : (step^[L]) A = A) :
    (scaled (readWord A L)).matrix.act (liftPair A) = liftPair A := by
  rw [← history_read (le_refl L) A,scaled_matrix _ (history_nodup _),actual_transfer hp,ret]

theorem original_score {A : ℕ × ℕ} (hp : PositiveState A) {L : ℕ}
    (ret : (step^[L]) A = A) : score (readWord A L) = 0 := by
  let ts := history L L (le_refl L)
  let divs := fun j : Fin L => actualDivisor A j.val
  have hv : (matrixOf divs ts).act (liftPair A) = liftPair A := by
    change (matrixOf _ (history L L _)).act _ = _
    rw [actual_transfer hp,ret]
  have h := closedPaths_mass divs (history_nodup (le_refl L))
    (z:=liftPair A) (by change (A.1 : ℚ) ≠ 0; exact_mod_cast hp.1.ne') hv
  have e := score_identity divs (history_nodup (le_refl L))
  rw [h,sub_self,mul_zero] at e
  rw [← history_read (le_refl L) A]
  exact_mod_cast e

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.packed_word
#print axioms Arxiv.«1207.5099».ThreeRun.original_score
