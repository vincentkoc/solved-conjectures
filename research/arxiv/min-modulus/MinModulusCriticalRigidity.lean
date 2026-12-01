import FormalConjectures.Arxiv.«2607.08366».MinModulus

/-! Column patterns that determine the possible linear combinations of multiplicity profiles. -/

set_option pp.fullNames true

namespace Arxiv.«2607.08366».CriticalProfiles

def Admissible (p n : ℕ) (w : ZMod p) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ n ∧ (z : ZMod p) = w

theorem short_lift {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p))
    (lo : -(p : ℤ) < b-a) (hi : b-a < p) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b p).mp h
  by_cases hpos : 0 < b-a
  · have := Int.le_of_dvd hpos hd
    omega
  by_cases hneg : 0 < -(b-a)
  · have := Int.le_of_dvd hneg (dvd_neg.mpr hd)
    omega
  omega

theorem unit_coefficient {p n : ℕ} {w : ZMod p} (hp : 2*n+4 < p)
    (pos : Admissible p n w) (neg : Admissible p n (-w)) (twice : Admissible p n (w+w)) :
    w = 0 ∨ w = 1 := by
  obtain ⟨a,ha,ua,ea⟩ := pos
  obtain ⟨b,hb,ub,eb⟩ := neg
  obtain ⟨c,hc,uc,ec⟩ := twice
  have eq : b = -a := short_lift (p := p) (by push_cast; rw [eb, ea]) (by omega) (by omega)
  have u : a ≤ 1 := by omega
  have eqc : c = a+a := short_lift (p := p) (by push_cast; rw [ec, ea]) (by omega) (by omega)
  rcases (show a = 0 ∨ a = 1 by omega) with h | h
  · left; simpa [h] using ea.symm
  · right; simpa [h] using ea.symm

theorem at_most_one {r p n : ℕ} (c : Fin r → ZMod p) (hp : 2*n+r+4 < p)
    (pos : ∀ j, Admissible p n (c j)) (neg : ∀ j, Admissible p n (-c j))
    (twice : ∀ j, Admissible p n (c j+c j)) (total : Admissible p n (-(∑ j, c j))) :
    (∀ j, c j = 0) ∨ ∃ i, ∀ j, c j = if j = i then 1 else 0 := by
  classical
  have h01 (j : Fin r) := unit_coefficient (by omega : 2*n+4 < p) (pos j) (neg j) (twice j)
  let S := Finset.univ.filter fun j => c j = 1
  have e : ∑ j, c j = (S.card : ZMod p) := by
    calc
      ∑ j, c j = ∑ j : Fin r, if c j = 1 then (1 : ZMod p) else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : c j = 1
        · simp [h]
        · rw [if_neg h]; exact (h01 j).resolve_right h
      _ = _ := by simp [S, Finset.sum_boole]
  obtain ⟨z,hz,uz,ez⟩ := total
  have size : S.card ≤ r := by simpa using Finset.card_le_univ S
  have exactz : z = -(S.card : ℤ) := short_lift (p := p) (by push_cast; rwa [e] at ez)
    (by omega) (by omega)
  have small : S.card ≤ 1 := by omega
  by_cases he : S.Nonempty
  · obtain ⟨i, hi⟩ := he
    right
    refine ⟨i, fun j => ?_⟩
    by_cases hj : c j = 1
    · have hjS : j ∈ S := by simp [S, hj]
      have same : j = i := Finset.card_le_one.mp small j hjS i hi
      rw [if_pos same, hj]
    · have hi1 : c i = 1 := (Finset.mem_filter.mp hi).2
      have hji : j ≠ i := fun h => hj (h ▸ hi1)
      simp [hji, (h01 j).resolve_right hj]
  · left
    intro j
    apply (h01 j).resolve_right
    intro hj
    exact he ⟨j, by simp [S, hj]⟩

#print axioms Arxiv.«2607.08366».CriticalProfiles.short_lift
#print axioms Arxiv.«2607.08366».CriticalProfiles.unit_coefficient
#print axioms Arxiv.«2607.08366».CriticalProfiles.at_most_one

end Arxiv.«2607.08366».CriticalProfiles
