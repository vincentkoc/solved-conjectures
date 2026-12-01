import SubprimeThreeRunWordScreen
import SubprimeThreeRunPairShape

/-! Substitute the chronological divisibility screen into the certified search. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

theorem linear_mono {g h : Divisors → Bool} (imp : ∀ d, g d=true → h d=true)
    (p : Corners) (d : Divisors) (i j : Slot) (x : ℕ)
    (hg : linearTest p g d i j x=true) : linearTest p h d i j x=true := by
  unfold linearTest at hg ⊢
  dsimp only at hg ⊢
  split
  · rfl
  · rename_i hn
    simp only [if_neg hn] at hg
    split
    · rename_i hy
      exact imp _ (by simpa only [if_pos hy] using hg)
    · rfl

theorem bound_mono (F : Divisors → ℤ) (u : List Slot) (d : Divisors) (k : ℕ)
    {g h : ℕ → Bool} (imp : ∀ B, g B=true → h B=true) (hg : boundNode F u d k g=true) :
    boundNode F u d k h=true := by
  unfold boundNode at hg ⊢
  dsimp only at hg ⊢
  split
  · rfl
  · rename_i hn
    rw [if_neg hn] at hg
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp hg
    exact Bool.and_eq_true_iff.mpr ⟨a,imp _ b⟩

theorem all_mono {α : Type} (l : List α) {g h : α → Bool}
    (imp : ∀ a ∈ l, g a=true → h a=true) (a : l.all g=true) : l.all h=true :=
  List.all_eq_true.mpr (fun x hx => imp x hx (List.all_eq_true.mp a x hx))

theorem verifyPairs_mono (F : Divisors → ℤ) {g h : Divisors → Bool}
    (imp : ∀ d, g d=true → h d=true) (fuel : ℕ) (u : List Slot) (d : Divisors) (k : ℕ)
    (hg : verifyPairs F g fuel u d k=true) : verifyPairs F h fuel u d k=true := by
  induction fuel generalizing u d k with
  | zero => contradiction
  | succ n ih =>
    match u with
    | [] | [_] => contradiction
    | [i,j] =>
      rw [verifyPairs] at hg ⊢
      apply bound_mono _ _ _ _ _ hg
      intro B
      apply all_mono
      intro v _ hv
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp hv
      exact Bool.and_eq_true_iff.mpr ⟨linear_mono imp _ _ _ _ _ l,linear_mono imp _ _ _ _ _ r⟩
    | i::j::l::rest =>
      rw [verifyPairs] at hg ⊢
      apply bound_mono _ _ _ _ _ hg
      intro B
      apply all_mono
      intro a _
      apply all_mono
      intro v _
      split
      · exact ih _ _ _
      · exact id

def screenChild (a b c : ℕ) (A B C : Scaled) (e : Bool) (i : Slot) : Bool :=
  verifyPairs (blockScore A B C e) (screenedTerminal (slots a b c)) 5
    ((List.finRange 6).filter (· ≠ i)) (Function.update (fun _ => 0) i 1) (key i 1)

theorem screen_child {a b c : ℕ} {A B C : Scaled} {e : Bool} {i : Slot}
    (hg : screenChild a b c A B C e i=true) : pairChild a b c A B C e i=true := by
  apply verifyPairs_mono _ _ _ _ _ _ hg
  intro d hd
  unfold legalTerminal
  by_cases valid : (List.finRange 6).all (fun j => allowed (d j))=true
  · have ad (j : Slot) := List.all_eq_true.mp valid j (List.mem_finRange j)
    simpa only [valid,Bool.not_true,Bool.false_or] using screened_sound ad hd
  · simp [show (List.finRange 6).all (fun j => allowed (d j))=false by simpa using valid]

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.screen_child
