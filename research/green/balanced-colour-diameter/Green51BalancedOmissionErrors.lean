import Green51ConditionalOmissionProbability

/-! # A common exponent for both sizes in a balanced partition -/

open scoped Pointwise

open Real Finset
open scoped Classical Pointwise
namespace Green51BalancedOmissions
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [DecidableEq V] [Fintype V]

noncomputable def balanced_error (N K s : ℝ) : ℝ :=
  s/N+(s*(2*s+s+1)+4*s*(2*s)+8*s^2)*(K+1)^3/N^2+s*K/(2*N)

theorem one_cell_log (B T : Finset V) (nz : 0∉T) (K s k : ℕ) (kp : 1 ≤ K)
    (low : K ≤ k) (high : k ≤ K+1) (small : T.card ≤ s)
    (used : Fintype.card V - B.card ≤ s*(K+1))
    (scale : 2*(3*s+1)*(K+1) ≤ Fintype.card V) :
    let N : ℝ := Fintype.card V
    0<omission_rate B T k ∧
      |log (omission_rate B T k)+(T.card:ℝ)*K^2/(2*N)| ≤ balanced_error N K s := by
  intro N
  have sc : 2*(2*s+T.card+1)*k  ≤  Fintype.card V := by
    apply le_trans _ scale
    apply Nat.mul_le_mul _ high
    omega
  have used' : Fintype.card V-B.card  ≤  (2*s)*k := by
    apply used.trans
    calc s*(K+1)  ≤  s*(k+k) := Nat.mul_le_mul_left _ (by omega)
         _ = _ := by ring
  have bound := conditional_log_probability B T nz k (2*s) (kp.trans low) used' sc
  obtain ⟨pos,bound⟩ := bound
  push_cast at bound
  have rle : (T.card:ℝ)  ≤  s := by exact_mod_cast small
  have kle : (k:ℝ)  ≤  (K:ℝ)+1 := by exact_mod_cast high
  have np : 0<N := by dsimp [N];exact_mod_cast Fintype.card_pos
  let u : ℝ := T.card*k*((k:ℝ)-1)/(2*N)
  let v : ℝ := T.card*K^2/(2*N)
  have delta : |v-u| ≤ (s:ℝ)*K/(2*N) := by
    have dr : |(K:ℝ)^2-k*((k:ℝ)-1)| = (K:ℝ) := by
      rcases (show k=K ∨ k=K+1 by omega) with eq|eq
      · rw [eq]
        rw [show (K:ℝ)^2-K*((K:ℝ)-1)=(K:ℝ) by ring,abs_of_nonneg (Nat.cast_nonneg K)]
      · rw [eq]
        push_cast
        rw [show (K:ℝ)^2-(K+1)*(K+1-1)= -(K:ℝ) by ring,abs_neg,abs_of_nonneg (Nat.cast_nonneg K)]
    rw [show v-u = T.card*((K:ℝ)^2-k*((k:ℝ)-1))/(2*N) by dsimp [u,v];ring,
      abs_div,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),dr,abs_of_pos (by positivity : 0<2*N)]
    gcongr
  refine ⟨pos,?_⟩
  change |log (omission_rate B T k)+v| ≤ _
  rw [show log (omission_rate B T k)+v=(log (omission_rate B T k)+u)+(v-u) by ring]
  apply (abs_add_le ..).trans
  unfold balanced_error
  apply add_le_add _ delta
  apply bound.trans
  gcongr

end Green51BalancedOmissions

#print axioms Green51BalancedOmissions.balanced_error
#print axioms Green51BalancedOmissions.one_cell_log
