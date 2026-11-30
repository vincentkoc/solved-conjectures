import Erdos722ProjectiveHoleCharts

/-! The center equation on a normalized binary projective quartet. -/

namespace Erdos722.HoleGeometry

open Matrix OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K]

local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

/-- Four points in cross-ratio coordinates. -/
def quartet (a : K) : Finset (OnePoint K) := {(∞ : OnePoint K), ((0:K) : OnePoint K), ((1:K) : OnePoint K), (a : OnePoint K)}

theorem quartet_card {a : K} (hz : a ≠ 0) (ho : a ≠ 1) : (quartet a).card = 4 := by
  simp [quartet, hz.symm, ho.symm]

/-- The chart with pole t and affine coordinate 1/(x−t). -/
def reciprocalChart (t : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, -t] (by simp [det_fin_two])

@[simp] theorem chart_pole (t : K) : reciprocalChart t • (↑t : OnePoint K) = ∞ := by
  simp [reciprocalChart, smul_some_eq_ite]

@[simp] theorem chart_infty (t : K) : reciprocalChart t • (∞ : OnePoint K) = ↑(0 : K) := by
  simp [reciprocalChart, smul_infty_eq_ite]

theorem chart_finite {x t : K} (hx : x ≠ t) :
    reciprocalChart t • (↑x : OnePoint K) = ↑(1 / (x-t)) := by
  simp [reciprocalChart, smul_some_eq_ite, ← sub_eq_add_neg, sub_ne_zero.mpr hx]

theorem center_omitted {t : OnePoint K} {B : Finset (OnePoint K)} (h : centered t B) :
    t ∉ B := by
  obtain ⟨g, hg, hh⟩ := h
  exact fun ht ↦ hh.1 (hg ▸ (mem_move g B t).mpr ht)

omit [DecidableEq K] in
private theorem reciprocal_sum [CharP K 2] {a t : K} (ht : t ≠ 0) (h1 : t ≠ 1)
    (ha : t ≠ a) : 1 / (0-t) + 1 / (1-t) + 1 / (a-t) = 0 ↔ t^2 = a := by
  have two : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hd : (0-t)*(1-t)*(a-t) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ht.symm) (sub_ne_zero.mpr h1.symm)) (sub_ne_zero.mpr ha.symm)
  have he : (1 / (0-t) + 1 / (1-t) + 1 / (a-t))*((0-t)*(1-t)*(a-t)) = a - t^2 := by
    field_simp [sub_ne_zero.mpr ht.symm, sub_ne_zero.mpr h1.symm, sub_ne_zero.mpr ha.symm, ht]
    linear_combination (2*t^2-(a+1)*t)*two
  constructor
  · intro h
    rw [h, zero_mul] at he
    exact (sub_eq_zero.mp he.symm).symm
  · intro h
    rw [h, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right hd

theorem normalized_center [CharP K 2] {a : K} (hz : a ≠ 0) (ho : a ≠ 1) (t : K) :
    centered (↑t) (quartet a) ↔ t^2 = a := by
  by_cases h0 : t = 0
  · subst t
    exact iff_of_false (fun h ↦ center_omitted h (by simp [quartet])) (by simpa using hz.symm)
  by_cases h1 : t = 1
  · subst t
    exact iff_of_false (fun h ↦ center_omitted h (by simp [quartet])) (by simpa using ho.symm)
  by_cases ha : t = a
  · subst t
    refine iff_of_false (fun h ↦ center_omitted h (by simp [quartet])) ?_
    intro hh
    exact ho ((mul_eq_left₀ hz).mp (by simpa only [sq] using hh))
  rw [centered_in_chart (reciprocalChart t) (chart_pole t), flat]
  have outside : ∞ ∉ move (reciprocalChart t) (quartet a) := by
    rw [← chart_pole t, mem_move]
    simp [quartet, h0, h1, ha]
  rw [and_iff_right outside, and_iff_right (show (move (reciprocalChart t) (quartet a)).card = 4 by
    simpa [move] using quartet_card hz ho), move, sum_map]
  change ∑ x ∈ quartet a, coord (reciprocalChart t • x) = 0 ↔ _
  simpa [quartet, hz.symm, ho.symm, chart_finite (Ne.symm h0), chart_finite (Ne.symm h1),
    chart_finite (Ne.symm ha), coord, add_assoc] using reciprocal_sum h0 h1 ha

theorem quartet_normal_form {B : Finset (OnePoint K)} (hb : B.card = 4) :
    ∃ (g : GL (Fin 2) K) (a : K), a ≠ 0 ∧ a ≠ 1 ∧ B = move g (quartet a) := by
  obtain ⟨x,y,z,w,hxy,hxz,hxw,hyz,hyw,hzw,rfl⟩ := card_eq_four.mp hb
  obtain ⟨g, hi, h0, h1⟩ := Sublines.exists_frame hxy hxz hyz
  obtain ⟨u, hu⟩ := (MulAction.toPerm g).surjective w
  change g • u = w at hu
  cases u with
  | infty => exact (hxw (hi.symm.trans hu)).elim
  | coe a =>
    refine ⟨g, a, fun h ↦ hyw (h0.symm.trans (h ▸ hu)), fun h ↦ hzw (h1.symm.trans (h ▸ hu)), ?_⟩
    simp [move, quartet, hi, h0, h1, hu]

#print axioms center_omitted
#print axioms normalized_center
#print axioms quartet_normal_form
end Erdos722.HoleGeometry
