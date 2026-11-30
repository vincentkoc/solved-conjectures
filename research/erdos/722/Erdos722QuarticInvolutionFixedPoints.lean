import Erdos722NormalizedQuarticNuclei

/-! Fixed points of the two double transpositions on a projective four-set. -/

namespace Erdos722.HoleGeometry
open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K]

/-- A point selection commuting with every projectivity on the four-subsets. -/
def equivariantSelection (f : Finset (OnePoint K) → OnePoint K) : Prop :=
  ∀ (g : GL (Fin 2) K) (B : Finset (OnePoint K)), B.card = 4 → f (move g B) = g • f B

private def swapZero (a : K) (hz : a ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, a; 1, 0] (by simp [det_fin_two, hz])

private def swapOne (a : K) (ho : a ≠ 1) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, -a; 1, -1] (by
    simp [det_fin_two]
    exact fun h ↦ ho (by linear_combination h))

private theorem first_stabilizes {a : K} (hz : a ≠ 0) :
    move (swapZero a hz) (quartet a) = quartet a := by
  classical
  simp only [move, quartet, map_insert, map_singleton, Equiv.coe_toEmbedding, MulAction.toPerm_apply]
  ext p
  simp [ swapZero, smul_infty_eq_ite, smul_some_eq_ite, hz]
  tauto

private theorem second_stabilizes {a : K} (ho : a ≠ 1) :
    move (swapOne a ho) (quartet a) = quartet a := by
  have hn : a + -1 ≠ 0 := by simpa only [← sub_eq_add_neg, sub_ne_zero] using ho
  classical
  simp only [move, quartet, map_insert, map_singleton, Equiv.coe_toEmbedding, MulAction.toPerm_apply]
  ext p
  simp [ swapOne, smul_infty_eq_ite, smul_some_eq_ite, hn]
  tauto

/-- Merely selecting a point equivariantly forces its square to be the
cross-ratio and forces characteristic two. No incidence axiom is used. -/
theorem forced_quartet_point {f : Finset (OnePoint K) → OnePoint K}
    (hf : equivariantSelection f) {a : K} (hz : a ≠ 0) (ho : a ≠ 1) :
    ∃ t : K, f (quartet a) = (↑t : OnePoint K) ∧ t^2 = a ∧ (2:K) = 0 := by
  have fix0 := hf (swapZero a hz) (quartet a) (quartet_card hz ho)
  have fix1 := hf (swapOne a ho) (quartet a) (quartet_card hz ho)
  rw [first_stabilizes] at fix0
  rw [second_stabilizes] at fix1
  cases hh : f (quartet a) with
  | infty => simp [hh, swapZero, smul_infty_eq_ite] at fix0
  | coe t =>
    rw [hh] at fix0 fix1
    have ht : t ≠ 0 := by
      rintro rfl
      simp [swapZero, smul_some_eq_ite] at fix0
    have eq0 : t = a / t := by simpa [swapZero, smul_some_eq_ite, ht] using fix0
    have hs : t^2 = a := by simpa only [sq] using (eq_div_iff ht).mp eq0
    have ht1 : t ≠ 1 := fun h ↦ ho (by simpa [h] using hs.symm)
    have hden : t + -1 ≠ 0 := by simpa only [← sub_eq_add_neg, sub_ne_zero] using ht1
    have eq1 : t = (t + -a) / (t + -1) := by simpa [swapOne, smul_some_eq_ite, hden] using fix1
    have he := (eq_div_iff hden).mp eq1
    have hp : (2:K) * (t*(t-1)) = 0 := by linear_combination he + hs
    exact ⟨t, rfl, hs, (mul_eq_zero.mp hp).resolve_right (mul_ne_zero ht (sub_ne_zero.mpr ht1))⟩

#print axioms forced_quartet_point
end Erdos722.HoleGeometry
