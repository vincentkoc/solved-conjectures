import Erdos722ProjectiveSublines

/-! Binary affine quadruples in projective coordinates. -/

namespace Erdos722.HoleGeometry

open Matrix OnePoint Finset
variable {K : Type*} [Field K]

/-- Affine coordinate, extended by zero at infinity for sums over finite points. -/
def coord : OnePoint K → K
  | ∞ => 0
  | (x : K) => x

variable [DecidableEq K]

/-- The image of a finite point set under a linear fractional transformation. -/
def move (g : GL (Fin 2) K) (B : Finset (OnePoint K)) : Finset (OnePoint K) :=
  B.map (MulAction.toPerm g).toEmbedding

@[simp] theorem mem_move (g : GL (Fin 2) K) (B : Finset (OnePoint K)) (x : OnePoint K) :
    g • x ∈ move g B ↔ x ∈ B :=
  Finset.mem_map' _

theorem move_mul (g h : GL (Fin 2) K) (B : Finset (OnePoint K)) :
    move (g * h) B = move g (move h B) := by
  ext x
  obtain ⟨y, hy⟩ := (MulAction.toPerm (g*h)).surjective x
  subst x
  change (g*h) • y ∈ _ ↔ (g*h) • y ∈ _
  rw [mem_move, mul_smul, mem_move, mem_move]

@[simp] theorem move_one (B : Finset (OnePoint K)) : move 1 B = B := by
  ext x
  simpa only [one_smul] using mem_move (1 : GL (Fin 2) K) B x

/-- A binary affine quadruple in the chart with infinity omitted. -/
def flat (B : Finset (OnePoint K)) : Prop :=
  ∞ ∉ B ∧ B.card = 4 ∧ ∑ x ∈ B, coord x = 0

/-- Some chart placing the proposed hole at infinity exhibits an affine quadruple. -/
def centered (t : OnePoint K) (B : Finset (OnePoint K)) : Prop :=
  ∃ g : GL (Fin 2) K, g • t = ∞ ∧ flat (move g B)

theorem centered_move (g : GL (Fin 2) K) (t : OnePoint K) (B : Finset (OnePoint K)) :
    centered (g • t) (move g B) ↔ centered t B := by
  constructor
  · rintro ⟨h, ht, hB⟩
    exact ⟨h*g, by simpa only [mul_smul] using ht, (move_mul h g B) ▸ hB⟩
  · rintro ⟨h, ht, hB⟩
    exact ⟨h*g⁻¹, by simpa only [mul_smul, inv_smul_smul] using ht,
      by rwa [← move_mul, inv_mul_cancel_right]⟩

theorem flat_affine [CharP K 2] {g : GL (Fin 2) K}
    (hi : g • (∞ : OnePoint K) = ∞) {B : Finset (OnePoint K)} (h : flat B) :
    flat (move g B) := by
  obtain ⟨hn, hc, hs⟩ := h
  have c := smul_infty_eq_self_iff.mp hi
  have d : g 1 1 ≠ 0 := fun hz ↦ g.det_ne_zero (by simp [det_fin_two, c, hz])
  have affine (x : OnePoint K) (hx : x ∈ B) :
      coord (g • x) = (g 0 0 / g 1 1) * coord x + g 0 1 / g 1 1 := by
    cases x with
    | infty => exact (hn hx).elim
    | coe x =>
      simp only [smul_some_eq_ite, c, zero_mul, zero_add, if_neg d, coord]
      ring
  refine ⟨fun hh ↦ hn ((mem_move g B ∞).mp (hi.symm ▸ hh)), by simpa [move] using hc, ?_⟩
  rw [move, sum_map]
  change ∑ x ∈ B, coord (g • x) = 0
  rw [sum_congr rfl affine, sum_add_distrib, ← mul_sum, hs, mul_zero, zero_add, sum_const, hc]
  rw [show 4 = 2+2 by decide, add_nsmul, CharTwo.add_self_eq_zero]

theorem centered_in_chart [CharP K 2] {t : OnePoint K}
    (g : GL (Fin 2) K) (ht : g • t = ∞) (B : Finset (OnePoint K)) :
    centered t B ↔ flat (move g B) := by
  refine ⟨?_, fun h ↦ ⟨g, ht, h⟩⟩
  rintro ⟨h, hh, hb⟩
  have fix : (g*h⁻¹) • (∞ : OnePoint K) = ∞ := by
    calc
      (g*h⁻¹) • (∞ : OnePoint K) = (g*h⁻¹) • (h • t) := by rw [hh]
      _ = ∞ := by simpa only [mul_smul, inv_smul_smul] using ht
  simpa only [← move_mul, inv_mul_cancel_right] using flat_affine fix hb

theorem centered_infty [CharP K 2] (B : Finset (OnePoint K)) :
    centered ∞ B ↔ flat B := by
  simpa only [move_one] using centered_in_chart (1 : GL (Fin 2) K) (one_smul _ _) B

#print axioms centered_move
#print axioms flat_affine
#print axioms centered_in_chart
end Erdos722.HoleGeometry
