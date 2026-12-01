import SubprimeThreeRunTerminal
import SubprimeThreeRunSearch

/-! Small divisibility witnesses on the prescribed chronological word. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

def trialFactors : List ℕ := [2,3,5,7,11,13,17]

def unexcluded (n bound : ℕ) : Bool :=
  trialFactors.all fun f => decide (bound ≤ f ∨ n % f ≠ 0)

theorem unexcluded_of {n b : ℕ} (h : ∀ f, 2 ≤ f → f ∣ n → b ≤ f) : unexcluded n b=true := by
  apply List.all_eq_true.mpr
  intro f hf
  apply decide_eq_true
  by_cases hd : n%f=0
  · exact Or.inl (h f ((show ∀ k ∈ trialFactors, 2 ≤ k by decide) f hf) (Nat.dvd_of_mod_eq_zero hd))
  · exact Or.inr hd

theorem no_small_prime {n : ℕ} (p : n.Prime) : unexcluded n n=true := by
  apply unexcluded_of
  intro f h d
  rcases (Nat.dvd_prime p).mp d with e | e <;> omega

def nodeScreen (n : ℕ) : Bool :=
  n==1 || (n%2==1 && unexcluded n n)

theorem screen_allowed {n : ℕ} (h : allowed n=true) : nodeScreen n=true := by
  rcases of_decide_eq_true h with h | ⟨p,ne⟩
  · simp [nodeScreen,h]
  · have odd := p.odd_of_ne_two ne
    have mod := Nat.odd_iff.mp odd
    simp [nodeScreen,mod,no_small_prime p]

def passes (n k : ℕ) : Bool :=
  decide (n%k=0 ∧ (k=1 ∨ k<n)) && unexcluded n (if k=1 then n else k)

theorem passes_divisor {n : ℕ} (hn : 2 ≤ n) : passes n (divisor n)=true := by
  by_cases p : n.Prime
  · simp [divisor,p,passes,no_small_prime p,Nat.mod_one]
  · have htwo := Nat.minFac_prime (by omega : n≠1)
    have hgt := htwo.two_le
    have lt := (Nat.not_prime_iff_minFac_lt hn).mp p
    have mod := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
    have small : unexcluded n n.minFac=true := unexcluded_of (fun _ h d => Nat.minFac_le_of_dvd h d)
    simp [divisor,p,passes,mod,lt,show n.minFac ≠ 1 by omega,small]

def follows (P : ℕ × ℕ) : List ℕ → Bool
  | [] => true
  | k::ks => passes (P.1+P.2) k && follows (P.2,(P.1+P.2)/k) ks

theorem follows_read (P : ℕ × ℕ) (hp : PositiveState P) (n : ℕ) :
    follows P (readWord P n).reverse=true := by
  induction n generalizing P with
  | zero => rfl
  | succ n ih =>
    have sum : 2 ≤ P.1+P.2 := by obtain ⟨a,b⟩ := hp; omega
    have hd : 0 < used P := by
      unfold used divisor
      split <;> simp [Nat.minFac_pos]
    have row := used_times_next P hp
    have next : (P.1+P.2)/(used P)=(step P).2 := by rw [← row,Nat.mul_div_cancel_left _ hd]
    rw [show n+1=1+n by omega,word_add,List.reverse_append]
    change (passes (P.1+P.2) (used P) && follows (P.2,(P.1+P.2)/(used P))
      (readWord (step P) n).reverse)=true
    rw [show passes (P.1+P.2) (used P)=true from passes_divisor sum,next]
    exact ih (step P) (iterate_positive P hp 1)

def screenedTerminal (t : Template) (d : Divisors) : Bool :=
  !(List.finRange 6).all (fun i => nodeScreen (d i)) ||
    let w := t.map (entry d)
    let m := scaled w
    let P := candidate m
    decide (0 < m.b ∧ P.1.Coprime P.2 ∧ 0 < P.1 ∧ 0 < P.2 ∧
      m.b*P.2 = (m.den-m.a)*P.1) && (!follows P w.reverse || known t.length P)

theorem screened_sound {t : Template} {d : Divisors} (ad : ∀ i, allowed (d i)=true)
    (h : screenedTerminal t d=true) : terminal t d=true := by
  have all : (List.finRange 6).all (fun i => nodeScreen (d i))=true :=
    List.all_eq_true.mpr (fun i _ => screen_allowed (ad i))
  unfold screenedTerminal at h
  simp only [all,Bool.not_true,Bool.false_or] at h
  obtain ⟨num,witness⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨pos,cop,x,y,row⟩ := of_decide_eq_true num
  apply decide_eq_true
  refine ⟨pos,cop,x,row,?_⟩
  by_cases hw : readWord (candidate (scaled (t.map (entry d)))) t.length = t.map (entry d)
  · have original := follows_read _ ⟨x,y⟩ t.length
    rw [hw] at original
    exact Or.inr (Or.inr (by simpa only [original,Bool.not_true,Bool.false_or] using witness))
  · exact Or.inl hw

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.follows_read
#print axioms Arxiv.«1207.5099».ThreeRun.screened_sound
