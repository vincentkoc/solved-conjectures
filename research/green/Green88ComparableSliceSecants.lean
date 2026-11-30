import Green88QuadraticGradientColours
import FormalConjectures.Arxiv.«1609.08688».sIncreasingrTuples

/-! A comparable pair in one coordinate plane has a nonzero secant against
any normal with a weak common sign and a strict entry on that plane. -/

namespace Green88ComparableSliceSecants

open Green88QuadraticGradientColours Arxiv.«1609.08688»

theorem strict_on_slice {α : Type*} [LinearOrder α] {x y : Fin 3 → α}
    {a : Fin 3} (he : x a = y a) (h : lt₂ x y) :
    ∀ i, i ≠ a → x i < y i := by
  obtain ⟨u, v, huv, hu, hv⟩ := h
  have hua : u ≠ a := by rintro rfl; exact (ne_of_lt hu) he
  have hva : v ≠ a := by rintro rfl; exact (ne_of_lt hv) he
  intro i hi
  have alt : i = u ∨ i = v := by omega
  rcases alt with rfl | rfl <;> assumption

def secant (g x y : Point) : ℝ := ∑ i, g i * (y i - x i)

theorem signed_secant (g x y : Point) (s : Bool) :
    signed s (secant g x y) = ∑ i, signed s (g i) * (y i - x i) := by
  cases s <;> simp [signed, secant, Finset.sum_neg_distrib]

theorem secant_ne_of_lt {x y g : Point} {c : Colour} (he : x c.1 = y c.1)
    (hxy : lt₂ x y) (hg : fits c g) : secant g x y ≠ 0 := by
  have hdir := strict_on_slice he hxy
  have hpos : 0 < signed c.2 (secant g x y) := by
    rw [signed_secant]
    obtain ⟨j, hj, hpos⟩ := hg.2
    apply Finset.sum_pos'
    · intro i _
      by_cases hi : i = c.1
      · subst i; simp [he]
      · exact mul_nonneg (hg.1 i hi) (sub_nonneg.mpr (hdir i hi).le)
    · exact ⟨j, Finset.mem_univ _, mul_pos hpos (sub_pos.mpr (hdir j hj))⟩
  intro hz
  simp [hz, signed] at hpos

theorem secant_ne {x y g : Point} {c : Colour} (he : x c.1 = y c.1)
    (hxy : IsComparable₂ x y) (hg : fits c g) : secant g x y ≠ 0 := by
  rcases hxy with h | h
  · exact secant_ne_of_lt he h hg
  · have rev := secant_ne_of_lt he.symm h hg
    have eq : secant g y x = -(secant g x y) := by
      simp only [secant, ← Finset.sum_neg_distrib, ← mul_neg, neg_sub]
    exact fun hz => rev (by simp [eq, hz])

end Green88ComparableSliceSecants

#print axioms Green88ComparableSliceSecants.strict_on_slice
#print axioms Green88ComparableSliceSecants.secant
#print axioms Green88ComparableSliceSecants.signed_secant
#print axioms Green88ComparableSliceSecants.secant_ne_of_lt
#print axioms Green88ComparableSliceSecants.secant_ne
