import Green51CubelikeClique
import Green51MaximumRootQuery

/-! # Recovery from an additive error in the maximum size -/

namespace Green51FibreGraphs
open Finset Green51FibreDefect
open scoped Pointwise Classical

theorem round_estimate (w M c p z k : ℕ) (hk : 0 < k) (exactSize : p + c = w*M)
    (cheap : 4*c < w) (lo : 4*p ≤ 4*z+w) (hi : 4*z ≤ 4*p+w) :
    k ≤ M ↔ w*(2*k-1) < 2*z := by
  have middle : w*(2*k-1) + w = 2*(w*k) := by
    calc
      _ = w*((2*k-1)+1) := (Nat.mul_succ _ _).symm
      _ = w*(2*k) := by congr 1; omega
      _ = _ := by ring
  constructor
  · intro le
    have prod := Nat.mul_le_mul_left w le
    omega
  · intro hit
    by_contra! small
    have prod := Nat.mul_le_mul_left w (show M+1 ≤ k by omega)
    rw [Nat.mul_succ] at prod
    omega

theorem approximate_clique_query (m n : ℕ) (hm : 0 < m) (room : 2*m+2 ≤ n)
    (R : Finset (Cube m)) (zero : 0 ∈ R) :
    ∃ P : Finset (Cube n × Cube m), Exact R P ∧ (∀ A : Finset (Cube n × Cube m), Exact R A → A.card ≤ P.card) ∧
      ∀ z, 4*P.card ≤ 4*z+2^n → 4*z ≤ 4*P.card+2^n →
      ∀ k, 0 < k → (k ≤ (SimpleGraph.addCayley (R : Set (Cube m))).cliqueNum ↔ 2^n*(2*k-1) < 2*z) := by
  classical
  obtain ⟨T,C,good,cap,cov,few,_,all⟩ := sharp_cube_maximum m hm R zero
  obtain ⟨P,rep,size,top⟩ := all n ((min_le_left _ _).trans (by omega))
  have scale : 4*2^(2*m) ≤ (2:ℕ)^n := by
    have h := Nat.pow_le_pow_right (show 0 < 2 by decide) room
    simpa only [pow_add, show (2:ℕ)^2=4 by decide, Nat.mul_comm 4] using h
  have cheap := cheap_bound (T := T) cov few
  have small : 4*cost T.card C < 2^n :=
    (Nat.mul_lt_mul_of_pos_left cheap (by decide : 0 < 4)).trans_le scale
  refine ⟨P, rep, top, fun z lo hi k hk => ?_⟩
  rw [cayley_maximum zero good cap]
  exact round_estimate _ _ _ _ _ _ hk size small lo hi

end Green51FibreGraphs

#print axioms Green51FibreGraphs.round_estimate
#print axioms Green51FibreGraphs.approximate_clique_query
