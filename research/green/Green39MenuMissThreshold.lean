import Green39BurntgogiSlice
import Green39IndependentHitting

/-! # Comparing the chance of missing a catalogue with directional frequency thresholds -/

open Finset Real Green39BurntgogiSlice Green39IndependentHitting
open scoped Classical

namespace Green39MenuMissThreshold

variable {X : Type*}

theorem indicator (S : Finset X) (P : X → Prop) :
    (∑ a∈S,mark (P a))=((S.filter P).card:ℝ) := by
  classical
  simp only [mark,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem sandwich (S : Finset X) (present : S.Nonempty) (F : X → ℝ)
    (unit : ∀ a∈S,0≤F a ∧ F a≤1) {x : ℝ} (xp : 0≤x) (x1 : x≤1) (n : ℕ) :
    let q := ((S.filter (fun a => x≤F a)).card:ℝ)/S.card
    let M := mean S (fun a => (1-F a)^n)
    (1-x)^n-q ≤ M ∧ M ≤ (1-x)^n+(1-q) := by
  classical
  intro q M
  let g := (1-x)^n
  have g0 : 0≤g := pow_nonneg (sub_nonneg.mpr x1) _
  have g1 : g≤1 := pow_le_one₀ (sub_nonneg.mpr x1) (sub_le_self _ xp)
  have pos : (0:ℝ)<S.card := by exact_mod_cast card_pos.mpr present
  have lo := sum_le_sum (s:=S) (f:=fun _ => g)
    (g:=fun a => (1-F a)^n+mark (x≤F a)) (by
      intro a ha
      obtain ⟨ap,a1⟩ := unit a ha
      by_cases yes : x≤F a
      · simp [mark,yes];linarith only [g1,pow_nonneg (sub_nonneg.mpr a1) n]
      · simpa [mark,yes] using pow_le_pow_left₀ (sub_nonneg.mpr x1) (sub_le_sub_left (le_of_not_ge yes) 1) n)
  have hi := sum_le_sum (s:=S) (f:=fun a => (1-F a)^n+mark (x≤F a))
    (g:=fun _ => g+1) (by
      intro a ha
      obtain ⟨ap,a1⟩ := unit a ha
      by_cases yes : x≤F a
      · simpa [mark,yes] using pow_le_pow_left₀ (sub_nonneg.mpr a1) (sub_le_sub_left yes 1) n
      · simp [mark,yes];linarith only [pow_le_one₀ (sub_nonneg.mpr a1) (sub_le_self 1 ap) (n:=n),g0])
  simp only [sum_add_distrib,indicator,sum_const,nsmul_eq_mul] at lo hi
  dsimp only [q,M,mean]
  constructor
  · apply (le_div_iff₀ pos).mpr
    rw [sub_mul,div_mul_cancel₀ _ pos.ne']
    change g*S.card-_≤_;linarith only [lo]
  · apply (div_le_iff₀ pos).mpr
    rw [add_mul,sub_mul,div_mul_cancel₀ _ pos.ne']
    change _≤g*S.card+(1*S.card-_);nlinarith only [hi]

#print axioms sandwich

end Green39MenuMissThreshold
