import HosoyaResidueCollisionCount
import HosoyaRankResidueCapacity

/-! Congruence tests with a Fibonacci recurrence occupy at most the rank capacity at each prime. -/
namespace Arxiv.«2211.10788».HosoyaLargerSieve
open Finset
open scoped Classical
noncomputable section

theorem recurrent_residue_bound {p : ℕ} (pr : p.Prime) (S : Finset ℕ) (A : ℕ)
    (f : ℕ → ZMod p) (step : ∀ n,f (n+2)=f n+f (n+1))
    (hits : ∀ n∈S,∃ j,f j=(A+n:ℕ)) : residueCount S p≤capacity p := by
  let : Fact p.Prime := ⟨pr⟩
  by_cases big : 11<p
  · let t := 4*fibonacciStepRank p 1
    have pos : 0<t := Nat.mul_pos (by decide) rank_positive
    let vals := (range t).image fun j => f j-(A:ZMod p)
    have sub : (S.image fun n : ℕ => (n:ZMod p))⊆vals := by
      intro r hr
      obtain ⟨n,hn,rfl⟩ := mem_image.mp hr
      obtain ⟨j,hj⟩ := hits n hn
      refine mem_image.mpr ⟨j%t,mem_range.mpr (Nat.mod_lt _ pos),?_⟩
      have h := (four_rank_period f step).map_mod_nat j
      change f (j%t)=f j at h
      rw [h,hj,Nat.cast_add]
      ring
    have lim := (card_le_card sub).trans (card_image_le.trans_eq (card_range t))
    simpa only [capacity,dif_pos (show p.Prime ∧ 11<p from ⟨pr,big⟩),residueCount] using lim
  · unfold residueCount
    exact card_le_univ _ |>.trans_eq (by simp [capacity,big,ZMod.card])

#print axioms recurrent_residue_bound
end
end Arxiv.«2211.10788».HosoyaLargerSieve
