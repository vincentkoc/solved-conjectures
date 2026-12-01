import HosoyaPrimeRowDigitSteps

/-! The canonical digit patterns of interior Hosoya entries, including the central carries. -/
namespace Arxiv.«2211.10788».DeterminantRows
open Nat

inductive RowWord : ℕ → List ℕ → Prop
  | gapTwo (b : ℕ) (hb : 2 ≤ b) : RowWord (b+2) [b+2,b]
  | gapFive (b : ℕ) (hb : 2 ≤ b) : RowWord (b+5) [b+5,b]
  | five : RowWord 5 [5]
  | six : RowWord 6 [6,2]
  | seven : RowWord 7 [7,4]
  | extendFour {r w} : RowWord r w → RowWord (r+4) ((r+4)::w)

theorem centre_five : (halfCell 2 0).zeckendorf=[5] := by
  rw [show halfCell 2 0=fib 5 by decide,single_digit (by decide)]
theorem centre_six : (halfCell 2 1).zeckendorf=[6,2] := by
  rw [show halfCell 2 1=fib 6+fib 2 by decide,two_digits (by decide) (by decide)]
theorem centre_seven : (halfCell 3 0).zeckendorf=[7,4] := by
  rw [show halfCell 3 0=fib 7+fib 4 by decide,two_digits (by decide) (by decide)]

theorem first_column_word (d : ℕ) (hd : 1 ≤ d) :
    RowWord (halfRow 1 d) (halfCell 1 d).zeckendorf := by
  rw [half_one,two_digits (by omega) (by omega)]
  convert RowWord.gapTwo (d+1) (by omega) using 1
  unfold halfRow;omega

theorem second_column_word (d : ℕ) :
    RowWord (halfRow 2 d) (halfCell 2 d).zeckendorf := by
  match d with
  | 0 => rw [centre_five];exact RowWord.five
  | 1 => rw [centre_six];exact RowWord.six
  | b+2 =>
    rw [half_two,two_digits (by omega) (by omega)]
    convert RowWord.gapFive (b+2) (by omega) using 1
    unfold halfRow;omega

theorem interior_word (a d : ℕ) (ha : 0 < a) (hr : 4 ≤ halfRow a d) :
    RowWord (halfRow a d) (halfCell a d).zeckendorf := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases one : a=1
    · subst a;exact first_column_word d (by unfold halfRow at hr;omega)
    by_cases two : a=2
    · subst a;exact second_column_word d
    let b:=a-2
    have e : a=b+2:=by dsimp [b];omega
    by_cases small : halfRow b d<4
    · have base : a=3 ∧ d=0 := by unfold halfRow at small;dsimp [b] at small;omega
      obtain ⟨rfl,rfl⟩:=base
      rw [centre_seven];exact RowWord.seven
    have word:=ih b (by dsimp [b];omega) (by dsimp [b];omega) (by omega)
    have step : halfRow a d=halfRow b d+4 := by unfold halfRow;omega
    rw [step,e,advance_digits]
    exact .extendFour word

theorem word_has_cell {r : ℕ} {w : List ℕ} (word : RowWord r w) :
    ∃ a d : ℕ,0<a ∧ r=halfRow a d ∧ w=(halfCell a d).zeckendorf := by
  induction word with
  | gapTwo b hb =>
    refine ⟨1,b-1,by decide,by unfold halfRow;omega,?_⟩
    rw [half_one,two_digits (by omega) (by omega)]
    congr 1 <;> simp [show b-1+1=b by omega,show b-1+3=b+2 by omega]
  | gapFive b hb =>
    exact ⟨2,b,by decide,by unfold halfRow;omega,by rw [half_two,two_digits hb (by omega)]⟩
  | five => exact ⟨2,0,by decide,rfl,centre_five.symm⟩
  | six => exact ⟨2,1,by decide,rfl,centre_six.symm⟩
  | seven => exact ⟨3,0,by decide,rfl,centre_seven.symm⟩
  | @extendFour r w _ ih =>
    obtain ⟨a,d,ha,rfl,rfl⟩:=ih
    exact ⟨a+2,d,by omega,by unfold halfRow;omega,(advance_digits a d).symm⟩

#print axioms interior_word
#print axioms word_has_cell
end Arxiv.«2211.10788».DeterminantRows
