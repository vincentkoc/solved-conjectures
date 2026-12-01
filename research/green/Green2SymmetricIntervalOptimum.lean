import Green2DoubledResidueFibres

/-! Symmetric integer intervals attain the leading coefficient in the odd-shift estimate. -/

namespace Green2SymmetricIntervalOptimum

open Green2DoubledResidueFibres Green2MidpointRunGaps

def interval (m : ℕ) : Finset ℤ := Finset.Icc (1-2*(m:ℤ)) (2*(m:ℤ)-1)

private def label (m : ℕ) (x : ℤ) : ℤ := min |x| (2*(m:ℤ)-1-|x|)

private theorem label_bounds {m : ℕ} {x : ℤ} (hx : x ∈ interval m) :
    label m x ∈ Finset.Icc 0 ((m:ℤ)-1) := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hx
  rw [Finset.mem_Icc]
  simp only [label, min_def, abs, max_def]
  split_ifs <;> omega

private theorem collision {m : ℕ} {x y : ℤ} (hx : x ∈ interval m) (hy : y ∈ interval m)
    (hne : x ≠ y) (he : label m x = label m y) : x+y ∈ interval m := by
  obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hx
  obtain ⟨hl',hr'⟩ := Finset.mem_Icc.mp hy
  show x+y ∈ Finset.Icc _ _
  rw [Finset.mem_Icc]
  simp only [label, min_def, abs, max_def] at he
  split_ifs at he <;> omega

theorem exact_maximum (m : ℕ) :
    Green2.maxRestrictedSumAvoidingSubsetSize (interval m) = m := by
  apply Nat.le_antisymm
  · apply Finset.sup_le
    intro S hS
    obtain ⟨hsub,hdis⟩ := Finset.mem_filter.mp hS
    have hs := Finset.mem_powerset.mp hsub
    have inj : Set.InjOn (label m) (↑S : Set ℤ) := by
      intro x hx y hy he
      by_contra hne
      have hz : x+y ∈ S.restrictedSumset :=
        Finset.mem_image.mpr ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hne⟩, rfl⟩
      exact Finset.disjoint_left.mp hdis hz (collision (hs hx) (hs hy) hne he)
    calc
      S.card = (S.image (label m)).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ (Finset.Icc (0:ℤ) ((m:ℤ)-1)).card := Finset.card_le_card (by
        intro _ hp
        obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hp
        exact label_bounds (hs hx))
      _ = m := by rw [Int.card_Icc]; omega
  · let S := Finset.Icc (m:ℤ) (2*(m:ℤ)-1)
    have hm : S.card = m := by dsimp [S]; rw [Int.card_Icc]; omega
    conv_lhs => rw [← hm]
    apply canonical_bound
    · intro x hx
      obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, hr⟩
    · intro x hx y hy _ ha
      have hl := (Finset.mem_Icc.mp hx).1
      have hl' := (Finset.mem_Icc.mp hy).1
      have hr := (Finset.mem_Icc.mp ha).2
      omega

theorem size (m : ℕ) (hm : 0 < m) : (interval m).card + 1 = 4*m := by
  simp only [interval, Int.card_Icc]
  omega

theorem one_run (m : ℕ) (hm : 0 < m) : starts (interval m) 1 = {1-2*(m:ℤ)} := by
  ext x
  simp only [starts, interval, Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  omega

end Green2SymmetricIntervalOptimum
