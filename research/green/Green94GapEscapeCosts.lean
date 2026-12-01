import Mathlib

/-! A candidate center can enter a gap and later leave it. Its last visit costs
at most the smaller of the gap length and the distance between the two shifts. -/

open Set MeasureTheory Filter Topology

namespace Green94GapEscapeCosts

def escape (u l a b : ℝ) : Set ℝ := {x | x+a ∈ Ioo u (u+l) ∧ x+b ∉ Ioo u (u+l)}

theorem measure_escape (u l a b : ℝ) :
    volume (escape u l a b) ≤ ENNReal.ofReal (min l |a-b|) := by
  rcases le_total b a with h|h
  · have sub : escape u l a b ⊆ Ioc (u-a) (min (u+l-a) (u-b)) := by
      intro x hx
      obtain ⟨⟨hx1,hx2⟩,out⟩ := hx
      have o : x+b ≤ u := by
        by_contra! t
        exact out ⟨t,by linarith⟩
      exact ⟨by linarith,le_min (by linarith) (by linarith)⟩
    have width : min (u+l-a) (u-b)-(u-a)=min l (a-b) := by
      rw [← min_sub_sub_right]
      congr 1 <;> ring
    have mono : volume (escape u l a b) ≤ volume (Ioc (u-a) (min (u+l-a) (u-b))) := measure_mono sub
    simpa only [Real.volume_Ioc,width,abs_of_nonneg (sub_nonneg.mpr h)] using mono
  · have sub : escape u l a b ⊆ Icc (max (u-a) (u+l-b)) (u+l-a) := by
      intro x hx
      obtain ⟨⟨hx1,hx2⟩,out⟩ := hx
      have o : u+l ≤ x+b := by
        by_contra! t
        exact out ⟨by linarith,t⟩
      exact ⟨max_le (by linarith) (by linarith),by linarith⟩
    have width : u+l-a-max (u-a) (u+l-b)=min l (b-a) := by
      rcases le_total (u-a) (u+l-b) with ha|ha
      · rw [max_eq_right ha,min_eq_right (by linarith)]
        ring
      · rw [max_eq_left ha,min_eq_left (by linarith)]
        ring
    have mono : volume (escape u l a b) ≤ volume (Icc (max (u-a) (u+l-b)) (u+l-a)) := measure_mono sub
    simpa only [Real.volume_Icc,width,abs_of_nonpos (sub_nonpos.mpr h),neg_sub] using mono

theorem last_exit {P : ℕ → Prop} (hit : ∃ n,P n) (leave : ∀ᶠ n in atTop, ¬ P n) :
    ∃ n,P n ∧ ¬ P (n+1) := by
  by_contra! stay
  obtain ⟨j,hj⟩ := hit
  have holds (k : ℕ) : P (j+k) := by
    induction k with
    | zero => simpa using hj
    | succ k ih => exact stay _ ih
  obtain ⟨m,hm⟩ := eventually_atTop.mp leave
  exact hm (j+m) (by omega) (holds m)

def damage (u l : ℝ) (s : ℕ → ℝ) : Set ℝ :=
  {x | x ∉ Ioo u (u+l) ∧ ∃ n,x+s n ∈ Ioo u (u+l)}

theorem damage_cover (u l : ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    damage u l s ⊆ {u} ∪ {u+l} ∪ ⋃ n,escape u l (s n) (s (n+1)) := by
  intro x hx
  obtain ⟨out,hit⟩ := hx
  by_cases left : x=u
  · exact Or.inl (Or.inl left)
  by_cases right : x=u+l
  · exact Or.inl (Or.inr right)
  have limit : Tendsto (fun n => x+s n) atTop (𝓝 x) := by simpa using tendsto_const_nhds.add hs
  have leave : ∀ᶠ n in atTop,x+s n ∉ Ioo u (u+l) := by
    by_cases before : x < u
    · filter_upwards [limit.eventually_lt_const before] with n hn
      exact fun h => (not_lt_of_ge hn.le) h.1
    · have after : u+l < x := by
        by_contra! h
        exact out ⟨lt_of_le_of_ne (le_of_not_gt before) (Ne.symm left),lt_of_le_of_ne h right⟩
      filter_upwards [limit.eventually_const_lt after] with n hn
      exact fun h => (not_lt_of_ge hn.le) h.2
  obtain ⟨n,hin,hout⟩ := last_exit hit leave
  exact Or.inr (mem_iUnion.mpr ⟨n,hin,hout⟩)

theorem measure_damage (u l : ℝ) {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 0)) :
    volume (damage u l s) ≤ ∑' n,ENNReal.ofReal (min l |s n-s (n+1)|) := by
  let E := fun n => escape u l (s n) (s (n+1))
  have cover : damage u l s ⊆ ({u} ∪ {u+l}) ∪ ⋃ n,E n := damage_cover u l hs
  have z : volume ({u} ∪ {u+l} : Set ℝ)=0 := ((finite_singleton u).union (finite_singleton (u+l))).measure_zero _
  calc
    volume (damage u l s) ≤ volume (({u} ∪ {u+l}) ∪ ⋃ n,E n) := measure_mono cover
    _ ≤ volume ({u} ∪ {u+l} : Set ℝ)+volume (⋃ n,E n) := measure_union_le _ _
    _ = volume (⋃ n,E n) := by rw [z,zero_add]
    _ ≤ ∑' n,volume (E n) := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum (fun n => measure_escape u l (s n) (s (n+1)))

end Green94GapEscapeCosts
