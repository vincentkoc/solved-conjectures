import Mathlib

/-! Ordinary subtractive Euclidean height dominates every signed even-CF ecf on opposite parities. -/
namespace Arxiv.«2501.03234».ThetaSubtractivePrefixCost

def height (a b : ℕ) : ℕ :=
  if a=0 ∨ b=0 then 0 else if a=b then 1 else if a<b then
    1+height a (b-a) else 1+height (a-b) b
termination_by a+b
decreasing_by all_goals omega

lemma zero_left (b : ℕ) : height 0 b=0 := by rw [height]; simp
lemma zero_right (a : ℕ) : height a 0=0 := by rw [height]; simp
lemma equal {a : ℕ} (ha : 0<a) : height a a=1 := by rw [height]; simp [ha.ne']
lemma up {a b : ℕ} (ha : 0<a) (hab : a<b) : height a b=1+height a (b-a) := by
  rw [height]; simp [ha.ne',(ha.trans hab).ne',hab.ne,hab]
lemma down {a b : ℕ} (hb : 0<b) (hab : b<a) : height a b=1+height (a-b) b := by
  rw [height]; simp [hb.ne',(hb.trans hab).ne',hab.ne',hab.not_gt]

theorem symmetric (a b : ℕ) : height a b=height b a := by
  induction H : a+b using Nat.strong_induction_on generalizing a b with
  | h N ih =>
    by_cases ha : a=0
    · subst a; rw [zero_left,zero_right]
    by_cases hb : b=0
    · subst b; rw [zero_left,zero_right]
    rcases lt_trichotomy a b with h|h|h
    · rw [up (by omega) h,down (by omega) h,ih (a+(b-a)) (by omega) a (b-a) rfl]
    · rw [h]
    · rw [down (by omega) h,up (by omega) h,ih ((a-b)+b) (by omega) (a-b) b rfl]

theorem reflect {a b : ℕ} (ha : 0<a) (hab : a<b) : height (b-a) b=height a b := by
  rw [up (by omega : 0<b-a) (by omega : b-a<b),up ha hab,
    Nat.sub_sub_self hab.le,symmetric (b-a) a]

theorem residue_drop {a b : ℕ} (ha : 0<a) (hab : a ≤ b) :
    height (b%a) a+1 ≤ height a b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases he : a=b
    · subst b; simp [zero_left,equal ha]
    have hlt : a<b := by omega
    rw [up ha hlt,Nat.mod_eq_sub_mod hab]
    by_cases hsmall : b-a<a
    · rw [Nat.mod_eq_of_lt hsmall,symmetric (b-a) a]
      omega
    · have h := ih (b-a) (by omega) (by omega)
      omega

def ecf : ℕ → ℕ → ℕ → ℤ := Nat.rec (fun _ _ => 0) (fun _ f a b =>
  if a=0 then 0 else 1-if b%(2*a)<a then f (b%(2*a)) a else -f (2*a-b%(2*a)) a)

theorem depth_bound (t a b : ℕ) : |ecf t a b| ≤ (t : ℤ) := by
  induction t generalizing a b with
  | zero => simp [ecf]
  | succ t ih =>
    change |(if a=0 then 0 else 1-if b%(2*a)<a then ecf t (b%(2*a)) a else -ecf t (2*a-b%(2*a)) a)| ≤ _
    rw [Nat.cast_succ]
    split_ifs with h h'
    · rw [abs_zero]; omega
    · have hh := abs_le.mp (ih (b%(2*a)) a)
      exact abs_le.mpr ⟨by omega,by omega⟩
    · have hh := abs_le.mp (ih (2*a-b%(2*a)) a)
      exact abs_le.mpr ⟨by omega,by omega⟩

private theorem next_drop {a b : ℕ} (ha : 0<a) (hab : a<b) (ho : (a+b)%2=1) :
    let r := b%(2*a)
    (if r<a then height r a else height (2*a-r) a)+1 ≤ height a b ∧
    (if r<a then r else 2*a-r)<a ∧ ((if r<a then r else 2*a-r)+a)%2=1 := by
  let r := b%(2*a)
  have hlt : r<2*a := Nat.mod_lt _ (by omega)
  have hm : r%a=b%a := Nat.mod_mod_of_dvd b (dvd_mul_left a 2)
  have hpar : r%2=b%2 := Nat.mod_mod_of_dvd b (dvd_mul_right 2 a)
  have hr : r ≠ a := by omega
  have h := residue_drop ha hab.le
  change (if r<a then height r a else height (2*a-r) a)+1 ≤ height a b ∧
    (if r<a then r else 2*a-r)<a ∧ ((if r<a then r else 2*a-r)+a)%2=1
  by_cases hsmall : r<a
  · simp only [if_pos hsmall]
    rw [Nat.mod_eq_of_lt hsmall] at hm
    exact ⟨hm ▸ h,hsmall,by omega⟩
  · simp only [if_neg hsmall]
    have hr' : a<r := by omega
    have hmod : r-a=b%a := by rwa [Nat.mod_eq_sub_mod hr'.le, Nat.mod_eq_of_lt (by omega : r-a<a)] at hm
    have hh := reflect (by omega : 0<r-a) (by omega : r-a<a)
    rw [show a-(r-a)=2*a-r by omega,hmod] at hh
    exact ⟨by simpa only [hh] using h,by omega,by omega⟩

theorem height_bound (t a b : ℕ) (hab : a<b) (ho : (a+b)%2=1) :
    |ecf t a b| ≤ (height a b : ℤ) := by
  induction t generalizing a b with
  | zero => simp [ecf]
  | succ t ih =>
    by_cases h₀ : a=0
    · simp [ecf,h₀,zero_left]
    have hd := next_drop (by omega : 0<a) hab ho
    change |(if a=0 then 0 else 1-if b%(2*a)<a then ecf t (b%(2*a)) a else -ecf t (2*a-b%(2*a)) a)| ≤ _
    rw [if_neg h₀]
    dsimp only at hd
    by_cases h : b%(2*a)<a
    · simp only [if_pos h] at hd ⊢
      have hh := abs_le.mp (ih _ _ hd.2.1 hd.2.2)
      have hx : ((height (b%(2*a)) a : ℕ) : ℤ)+1 ≤ height a b := by exact_mod_cast hd.1
      exact abs_le.mpr ⟨by omega,by omega⟩
    · simp only [if_neg h] at hd ⊢
      have hh := abs_le.mp (ih _ _ hd.2.1 hd.2.2)
      have hx : ((height (2*a-b%(2*a)) a : ℕ) : ℤ)+1 ≤ height a b := by exact_mod_cast hd.1
      exact abs_le.mpr ⟨by omega,by omega⟩

#print axioms depth_bound
#print axioms height_bound
end Arxiv.«2501.03234».ThetaSubtractivePrefixCost
