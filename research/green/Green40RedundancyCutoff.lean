import Green40PlateauDensity

/-! # Last feasible redundancy at each length -/

open Finset Filter Topology Green40 Green33PowerBasisMinimum Green33BinaryDirections
  Green40CodeBasisThreshold Green40PlateauDensity Green40RadiusTwoBall
open scoped Classical ENNReal

namespace Green40RedundancyCutoff

theorem size_unbounded : Tendsto basisSize atTop atTop := by
  have power := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)
  apply tendsto_atTop_atTop.mpr
  intro B
  obtain ⟨D,hD⟩ := (tendsto_atTop_atTop.mp power) (B^2+1)
  refine ⟨D,fun d hd => ?_⟩
  obtain ⟨S,hs,eq⟩ := exists_minimum false (show 1≤Fintype.card (Cube d) from Fintype.card_pos)
  have h:= Green33PowerCountingBounds.counting hs
  rw [one_mul,eq,cube_card] at h
  change B ≤ minimum (Cube d) false 1
  by_contra! lt
  have := Nat.pow_le_pow_left lt.le 2
  have := hD d hd
  omega

private lemma first_crosses (N : ℕ) : ∃ d, N+1 < basisSize (d+1) := by
  obtain ⟨D,hd⟩ := tendsto_atTop_atTop.mp size_unbounded (N+2)
  exact ⟨D,hd _ (by omega)⟩

noncomputable def last (N : ℕ) : ℕ := Nat.find (first_crosses N)

theorem bounds (N : ℕ) : basisSize (last N) ≤ N+1 ∧ N+1 < basisSize (last N+1) := by
  refine ⟨?_,Nat.find_spec (first_crosses N)⟩
  cases e : last N with
  | zero =>
    obtain ⟨S,_,sz⟩ := exists_minimum false (show 1≤Fintype.card (Cube 0) from Fintype.card_pos)
    have cap := S.card_le_univ
    rw [cube_card] at cap
    change minimum (Cube 0) false 1≤N+1
    omega
  | succ d =>
    have less : d < Nat.find (first_crosses N) := by change d<last N; omega
    exact le_of_not_gt (Nat.find_min (first_crosses N) less)

theorem last_tendsto : Tendsto last atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro d
  refine ⟨basisSize d,fun N hN => ?_⟩
  by_contra! h
  exact (not_lt_of_ge ((basisSize_mono h).trans (hN.trans (Nat.le_succ _)))) (bounds N).2

theorem density_exact (N : ℕ) : minDensity N 2=ratio N (last N) :=
  plateau (bounds N).1 (bounds N).2

theorem ratio_mono (d : ℕ) : Monotone (fun N => ratio N d) := by
  intro a b h
  have v := volume a
  have w := volume b
  have le : Nat.card (hammingBall a 2)≤Nat.card (hammingBall b 2) := by
    have := Nat.pow_le_pow_left h 2
    omega
  exact ENNReal.div_le_div_right (by exact_mod_cast le) _

#print axioms size_unbounded
#print axioms density_exact
#print axioms last_tendsto
#print axioms ratio_mono
end Green40RedundancyCutoff
