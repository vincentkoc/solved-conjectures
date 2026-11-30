import Green51MinimumHyperplaneBlockers
import Green51CosetThreshold

/-! # Affine-basis complements at the hyperplane density threshold -/

open scoped Pointwise

open Finset Real Green53ParityThreshold Green51TopLayers Green50Sharp Green51Hyperplane
open scoped Classical Pointwise BigOperators
namespace Green51ShellCompletions

theorem even_shell (k : ℕ) (hk : 0 < k) :
    ∃ A : Finset (𝔽₂ (2*k)), A + A = Green50Sharp.ball (2*k) (2*k - 2) ∧
      2 * A.card + (2 * k).choose k = 2 ^ (2*k) := by
  classical
  let e := supportEquiv (2*k)
  let P := (univ : Finset (Finset (Fin (2*k)))).filter fun S => S.card < k
  let A := Green50Sharp.ball (2*k) (k-1)
  have size : A.card = P.card := by
    have same : A = P.map e.symm.toEmbedding := by
      ext x
      rw [mem_map_equiv]
      change x ∈ Green50Sharp.ball (2*k) (k-1) ↔ supp x ∈ P
      simp only [Green50Sharp.ball,P,mem_filter,mem_univ,true_and]
      exact (Nat.lt_iff_le_pred hk).symm
    rw [same,card_map]
  refine ⟨A,?_,?_⟩
  · dsimp [A];rw [ball_double,show 2*(k-1) = 2*k-2 by omega]
  · rw [size];exact Green53FoldedCube.strict_layers_card (J := Fin (2*k)) k (Fintype.card_fin _)

theorem all_ranks (n : ℕ) (hn : 9 ≤ n) :
    ∃ A : Finset (𝔽₂ n), A + A = Green50Sharp.ball n (n - 2) ∧
      threshold n - 3 * n / (2 : ℝ)^n ≤ (A.dens : ℝ) := by
  classical
  let k := n/2
  have dim : 2*k ≤ n ∧ n ≤ 2*k+1 := by dsimp [k];omega
  have kp : 4 ≤ k := by dsimp [k];omega
  have witness : ∃ A : Finset (𝔽₂ n),A + A = Green50Sharp.ball n (n-2) ∧
      2^n ≤ 2*A.card + 2^(n%2)*(2*k).choose k + 6*n := by
    rcases Nat.eq_or_lt_of_le dim.1 with eq | lt
    · obtain ⟨A,full,counts⟩ := even_shell k (by omega)
      have r : n%2 = 0 := by omega
      rw [r,←eq]
      exact ⟨A,full,by simp;omega⟩
    · have eq : n = 2*k+1 := by omega
      have r : n%2 = 1 := by omega
      obtain ⟨A,full,counts⟩ := odd_shell k kp
      rw [r,eq]
      exact ⟨A,by simpa [show 2*k+1-2 = 2*k-1 by omega] using full,by rw [pow_succ];simp;omega⟩
  obtain ⟨A,full,h⟩ := witness
  refine ⟨A,full,?_⟩
  have mass : (2 : ℝ)^n ≤ 2*(A.card : ℝ)+2^(n%2)*((2*k).choose k : ℝ)+6*n := by exact_mod_cast h
  have split : (2 : ℝ)^n = 2^(n%2)*2^(2*k) := by rw [←pow_add];congr 1;dsimp [k];omega
  rw [threshold,halfLayer,nnratCast_dens]
  simp only [𝔽₂,𝔽,Fintype.card_fun,Fintype.card_fin,ZMod.card,Nat.cast_pow,Nat.cast_ofNat]
  change 1/2 - ((2*k).choose k : ℝ)/(2*2^(2*k)) - 3*n/2^n ≤ A.card/2^n
  rw [split] at mass ⊢
  field_simp
  nlinarith only [mass]

end Green51ShellCompletions

#print axioms Green51ShellCompletions.even_shell
#print axioms Green51ShellCompletions.all_ranks
