import Green33SameOrderRepair
import Green33CyclicSeedFibers
import Green33QuarticSeed

/-! Exact minimum cost of an anchored weighted certificate at order 130. -/
open Finset
namespace Green33WeightedFrontier
open Green33ApproximateCovers Green33StrictReduction

def repairCosts130 : Set ℝ := {T | ∃ (A L : Finset (ZMod 130)) (b d : ZMod 130 → ℕ),
  A.Nonempty ∧ (∀ a∈A,1≤b a) ∧ (∀ u∈L,0<d u) ∧
  (∀ z∉strictSums A, ∃ a∈A, ∃ u∈L, a+u=z ∧ d u≤b a) ∧
  certificateCost (M:=(130:ℕ+)) A L b d=T}

theorem weighted_minimum_130 : IsLeast repairCosts130 18 := by
  constructor
  · let A := Green33QuarticSeed.seed
    have card : A.card=18 := Green33QuarticSeed.seed_card
    refine ⟨A,∅,fun _=>1,fun _=>1,card_pos.mp (by omega),by simp,by simp,?_,?_⟩
    · intro z hz
      exact (hz (mem_strictSums.mpr (Green33QuarticSeed.seed_strict z))).elim
    · simp [certificateCost,charge,card]
  · rintro T ⟨A,L,b,d,nonempty,base,pos,cover,rfl⟩
    by_contra! better
    let T := certificateCost (M:=(130:ℕ+)) A L b d
    change T<18 at better
    obtain ⟨low,_,_⟩ := frontier_bounds (M:=(130:ℕ+)) A L b d base pos cover
    have positive : 0≤T := le_trans (by positivity) low
    have record : 65*T^2≤162*(130:ℝ) := by
      have bound := mul_self_le_mul_self positive better.le
      nlinarith only [bound]
    obtain ⟨C,_,full,cost⟩ := record_to_strict (M:=(130:ℕ+)) A L nonempty b d base pos cover record (by decide)
    have lt : (C.card:ℝ)<18 := cost.trans_lt better
    have small : C.card<18 := by exact_mod_cast lt
    have strict : StrictCover C := fun z => mem_strictSums.mp (full ▸ mem_univ z)
    have capacity := Green33CyclicSeedFibers.cyclic_strict_order (130:ℕ+) C strict
    change 2*130+2*C.card≤C.card^2+4 at capacity
    have weaker : C.card^2≤17*C.card := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    omega

#print axioms weighted_minimum_130
end Green33WeightedFrontier
