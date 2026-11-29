import Green51HyperplaneCylinderLift

/-! # All intermediate values occur when upward steps tend to zero -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51CircuitQuantization

theorem intermediate_cluster {u : ℕ → ℝ} {a x b : ℝ} (ax : a<x) (xb : x<b)
    (lo : MapClusterPt a atTop u) (hi : MapClusterPt b atTop u)
    (steps : ∀ ε : ℝ, 0<ε → ∀ᶠ n : ℕ in atTop, u (n+1)<u n+ε) :
    MapClusterPt x atTop u := by
  classical
  apply Metric.nhds_basis_ball.mapClusterPt_iff_frequently.mpr
  intro ε pos
  apply frequently_atTop.mpr
  intro N
  obtain ⟨M,after⟩ := eventually_atTop.mp (steps ε pos)
  obtain ⟨i,large,lower⟩ := frequently_atTop.mp (lo.frequently (Iio_mem_nhds ax)) (max M N)
  obtain ⟨j,ij,upper⟩ := frequently_atTop.mp (hi.frequently (Ioi_mem_nhds xb)) i
  have below : u i<x := lower
  have above : x<u j := upper
  have ex : ∃ k, i≤k ∧ x≤u k := ⟨j,ij,above.le⟩
  let k := Nat.find ex
  obtain ⟨ik,xk⟩ : i≤k ∧ x≤u k := Nat.find_spec ex
  have ik' : i<k := lt_of_le_of_ne ik (fun eq => (not_le_of_gt below) (eq ▸ xk))
  have prev : u (k-1)<x := by
    by_contra! jump
    exact Nat.find_min ex (show k-1<k by omega) ⟨by omega,jump⟩
  have uk := after (k-1) (by omega)
  rw [show k-1+1=k by omega] at uk
  refine ⟨k,by omega,?_⟩
  rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr xk)]
  linarith only [uk,prev]

theorem small_steps (ε : ℝ) (pos : 0<ε) :
    ∀ᶠ n : ℕ in atTop, secondary (n+1)< secondary n+ε := by
  obtain ⟨K,hK⟩ := exists_nat_gt (1/ε)
  filter_upwards [eventually_ge_atTop 32,eventually_ge_atTop (2^K)] with n hn nk
  have nat := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : n≠0)).2 nk
  have inv_pos := one_div_pos.mpr pos
  have lg : 1/ε<(Nat.log 2 n:ℝ) := hK.trans_le (by exact_mod_cast nat)
  have lpos : 0<(Nat.log 2 n:ℝ) := inv_pos.trans lg
  have go : (1:ℝ)/(Nat.log 2 n)<ε := (one_div_lt lpos pos).mpr lg
  have inc : (Nat.log 2 n:ℝ)≤Nat.log 2 (n+1) := by exact_mod_cast Nat.log_mono_right (b:=2) (Nat.le_succ n)
  have above : 0≤reduction n+1 := by linarith only [(outer_window hn).1,lpos]
  have s := div_le_div_of_nonneg_right (one_step hn) (lpos.trans_le inc).le
  have q := div_le_div_of_nonneg_left above lpos inc
  dsimp only [secondary]
  have chain := s.trans q
  rw [add_div] at chain
  linarith only [chain,go]

end Green51CircuitQuantization

#print axioms Green51CircuitQuantization.intermediate_cluster
#print axioms Green51CircuitQuantization.small_steps
