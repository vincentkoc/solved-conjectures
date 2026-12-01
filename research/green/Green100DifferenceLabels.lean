import Green100CyclicTranslationDefects

/-! Label each output difference by the unique input taking that value.
The concentration of the labels is controlled by failures of additivity
of the successor permutation on the output group. -/

open Finset Green100CyclicTranslationDefects

namespace Green100DifferenceLabels

variable {n : ℕ} [NeZero n] {G : Type*} [AddCommGroup G]

def shift (f : ZMod n ≃ G) (y : G) := f (f.symm y+1)

def label (f : ZMod n ≃ G) (h x : ZMod n) := f.symm (f (x+h)-f x)

omit [NeZero n] in
theorem missing_value (hn : 1 < n) (f : ZMod n ≃ G) (h : ZMod n) :
    ∃ w,∀ x,label f h x≠w := by
  by_cases hz : h=0
  · refine ⟨f.symm 0+1,?_⟩
    intro x
    have one : (1:ZMod n)≠0 := by
      intro eq
      have := congrArg ZMod.val eq
      simp [ZMod.val_one'' (by omega : n≠1)] at this
    simpa [label,hz] using (show f.symm 0≠f.symm 0+1 by
      intro he
      apply one
      linear_combination -he)
  · refine ⟨f.symm 0,?_⟩
    intro x
    simpa [label,sub_eq_zero,f.injective.eq_iff] using hz

theorem collision_bound (hn : 1 < n) (f : ZMod n ≃ G) (h : ZMod n) :
    ∑ y,(fibre (label f h) y).card^2 ≤ n*(defects (label f h)).card := by
  obtain ⟨w,hw⟩ := missing_value hn f h
  have mass : ∑ y,(fibre (label f h) y).card=n := by
    simpa [fibre] using sum_card_fiberwise_eq_card_filter (univ : Finset (ZMod n)) univ (label f h)
  calc
    _ ≤ ∑ y,(fibre (label f h) y).card*(defects (label f h)).card :=
      sum_le_sum (fun y _ => by rw [sq]; exact Nat.mul_le_mul_left _ (fibre_le_defects hn _ w hw y))
    _ = _ := by rw [← sum_mul,mass]

omit [NeZero n] in
theorem defect_iff (f : ZMod n ≃ G) (h x : ZMod n) :
    label f h (x+1)≠label f h x+1 ↔
      shift f (f x+(f (x+h)-f x)) ≠ shift f (f x)+shift f (f (x+h)-f x) := by
  have eqv : label f h (x+1)=label f h x+1 ↔
      shift f (f x+(f (x+h)-f x)) = shift f (f x)+shift f (f (x+h)-f x) := by
    rw [← f.injective.eq_iff]
    simp only [label,shift,Equiv.apply_symm_apply,Equiv.symm_apply_apply,
      show ∀ a b : G,a+(b-a)=b by intros; abel,
      show x+1+h=x+h+1 by abel]
    rw [sub_eq_iff_eq_add]
    simp only [add_comm]
  exact not_congr eqv

end Green100DifferenceLabels
