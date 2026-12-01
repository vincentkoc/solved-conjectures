import SubprimeThreeRunPairSearch

/-! Certify a run configuration with the two-divisor equation and the original step. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

def legalTerminal (t : Template) (d : Divisors) : Bool :=
  !(List.finRange 6).all (fun i => allowed (d i)) || terminal t d

def pairChild (a b c : ℕ) (A B C : Scaled) (e : Bool) (i : Slot) : Bool :=
  verifyPairs (blockScore A B C e) (legalTerminal (slots a b c)) 5
    ((List.finRange 6).filter (· ≠ i)) (Function.update (fun _ => 0) i 1) (key i 1)

def SoundShape (a b c : ℕ) : Prop :=
  ∀ {A B C : ℕ × ℕ} {p q r s u v : ℕ},
    ActualRun A B a p q → ActualRun B C b r s → ActualRun C A c u v →
    A.1.Coprime A.2 → known (a+b+c+6) A = true

theorem sound_of_checked {a b c : ℕ} (h : checkShape a b c=true) : SoundShape a b c :=
  fun ha hb hc cop => shape_known ha hb hc cop h

theorem minimum_unit {t : Template} {d : Divisors} (pos : ∀ i, 0 < d i)
    (ad : ∀ i, allowed (d i)=true) (z : evalScore t d=0)
    (upper : evalScore t (fun _ => 3) < 0) :
    ∃ i, d i=1 ∧ ∀ j, key i (d i) ≤ key j (d j) := by
  obtain ⟨i,_,hmin⟩ := (Finset.univ : Finset Slot).exists_min_image (fun v => key v (d v))
    ⟨0,Finset.mem_univ _⟩
  have m (j : Slot) : key i (d i) ≤ key j (d j) := hmin j (Finset.mem_univ _)
  have eq : d i = 1 := by
    by_contra ne
    have min (j : Slot) : d i ≤ d j := by
      have h := m j
      have := i.isLt
      have := j.isLt
      unfold key at h
      omega
    have alt := of_decide_eq_true (ad i)
    change d i=1 ∨ (d i).Prime ∧ d i≠2 at alt
    have bound : 3 ≤ d i := by have := pos i; omega
    exact (not_le.mpr upper) (score_upper z (fun j => Or.inr ⟨by decide,le_trans bound (min j)⟩))
  exact ⟨i,eq,m⟩

theorem certified_pairs {a b c : ℕ} {A B C : Scaled} {e : Bool}
    (ha : A=averages a) (hb : B=averages b) (hc : C=averages c)
    (he : e=decide ((a+b+c+6)%2=0)) (upper : evalScore (slots a b c) (fun _ => 3) < 0)
    (checked : ∀ i, pairChild a b c A B C e i = true) : SoundShape a b c := by
  subst A; subst B; subst C; subst e
  intro P Q R p q r s u v ha hb hc cop
  let t := slots a b c
  let d := pack p q r s u v
  have hL : t.length = (a+2)+(b+2)+(c+2) := by rw [slots_length]; omega
  have len : t.length = a+b+c+6 := slots_length a b c
  have hword : readWord P t.length = t.map (entry d) := hL ▸ packed_word ha hb hc
  have ret : (step^[t.length]) P = P := by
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

  obtain ⟨i,eq,m⟩ := minimum_unit pos ad z upper
  have test := pairs_sound (slot_count a b c) _ (block_score a b c) (legalTerminal t) ht
    (slots_seen a b c) pos ad z 5 ((List.finRange 6).filter (· ≠ i))
    (Function.update (fun _ => 0) i 1) (key i 1) ((List.nodup_finRange 6).filter _)
  have accept : legalTerminal t d = true := by
    apply test _ _ (checked i)
    · intro j hj
      have ji : j=i := by
        by_contra ne
        exact hj (List.mem_filter.mpr ⟨List.mem_finRange j,by simp [ne]⟩)
      subst j
      simp [eq]
    · intro j _
      simpa [eq] using m j
  have valid : (List.finRange 6).all (fun j => allowed (d j))=true :=
    List.all_eq_true.mpr (fun j _ => ad j)
  have term : terminal t d=true := by simpa [legalTerminal,valid] using accept
  exact len ▸ terminal_sound ha.positive cop hword ret term

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.certified_pairs
