import Mathlib

open Finset
namespace Firoozbakht.GlobalInversions

/-- Count all starts with a steep secant to any later endpoint in the interval. -/
theorem forward_count (f : ℕ → ℝ) (mono : Monotone f) {w : ℝ} (hw : 0 ≤ w)
    (E : Finset ℕ) {a b : ℕ} (ab : a ≤ b) (lower : ∀ i ∈ E, a ≤ i)
    (hit : ∀ i ∈ E, ∃ j, i<j ∧ j≤b ∧ w*((j:ℝ)-i) ≤ f j-f i) :
    w*E.card ≤ f b-f a := by
  classical
  induction h : E.card using Nat.strong_induction_on generalizing a E with
  | h count ih =>
    by_cases empty : E=∅
    · rw [←h,empty]; simpa using sub_nonneg.mpr (mono ab)
    have nonempty := Finset.nonempty_iff_ne_empty.mpr empty
    let m := E.min' nonempty
    have mem : m ∈ E := E.min'_mem nonempty
    obtain ⟨j,mj,jb,slope⟩ := hit m mem
    let L := E.filter (·<j)
    let R := E.filter (j≤·)
    have split : L.card+R.card=E.card := by
      simpa [L,R,not_lt] using E.card_filter_add_card_filter_not (fun x => x<j)
    have pos : 0<L.card := card_pos.mpr ⟨m,mem_filter.mpr ⟨mem,mj⟩⟩
    have rlt : R.card<count := by omega
    have tail := ih R.card rlt R jb (fun i hi => (mem_filter.mp hi).2)
      (fun i hi => hit i (mem_filter.mp hi).1) rfl
    have incl : L ⊆ Ico m j := by
      intro x hx
      obtain ⟨xe,xj⟩ := mem_filter.mp hx
      exact mem_Ico.mpr ⟨E.min'_le _ xe,xj⟩
    have lc := card_le_card incl
    rw [Nat.card_Ico] at lc
    have len : (L.card : ℝ) ≤ (j:ℝ)-m := by
      rw [←Nat.cast_sub mj.le]; exact_mod_cast lc
    have counted : (L.card:ℝ)+R.card=E.card := by exact_mod_cast split
    have start := mono (lower m mem)
    rw [←h,←counted,mul_add]
    linarith only [mul_le_mul_of_nonneg_left len hw,slope,tail,start]

/-- The same bound counts all right endpoints of steep secants. -/
theorem backward_count (f : ℕ → ℝ) (mono : Monotone f) {w : ℝ} (hw : 0 ≤ w)
    (E : Finset ℕ) {a b : ℕ} (ab : a ≤ b) (upper : ∀ i ∈ E, i ≤ b)
    (hit : ∀ i ∈ E, ∃ j, a ≤ j ∧ j < i ∧ w*((i:ℝ)-j) ≤ f i-f j) :
    w*E.card ≤ f b-f a := by
  let flip := fun i : ℕ => b-i
  let g := fun i : ℕ => -f (flip i)
  have mg : Monotone g := fun _ _ h => neg_le_neg (mono (Nat.sub_le_sub_left h b))
  have inj : Set.InjOn flip E := by
    intro x hx y hy eq
    have := upper x hx
    have := upper y hy
    dsimp [flip] at eq
    omega
  have count := forward_count g mg hw (E.image flip) (a := 0) (b := b-a)
    (Nat.zero_le _) (fun _ _ => Nat.zero_le _) (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,aj,ji,slope⟩ := hit i hi
      have ib := upper i hi
      have jb : j≤b := by omega
      refine ⟨flip j,by dsimp [flip]; omega,by dsimp [flip]; omega,?_⟩
      have diff : (↑(flip j):ℝ)-flip i=(i:ℝ)-j := by
        dsimp [flip]; rw [Nat.cast_sub jb,Nat.cast_sub ib]; ring
      dsimp only [g]
      rw [diff, show flip (flip j)=j by dsimp [flip]; omega,
        show flip (flip i)=i by dsimp [flip]; omega]
      linarith only [slope])
  rw [card_image_of_injOn inj] at count
  simp [g,flip,Nat.sub_sub_self ab] at count
  linarith only [count]

#print axioms Firoozbakht.GlobalInversions.backward_count
#print axioms Firoozbakht.GlobalInversions.forward_count
end Firoozbakht.GlobalInversions
