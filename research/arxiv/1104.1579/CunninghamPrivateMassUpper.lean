import CunninghamPrivateFactorScales

/-! The sharp leading coefficient of the maximal residue-class mean. -/
namespace CunninghamChain.PrivateFactors
open Finset Filter Real Topology
noncomputable section

theorem mass_upper : ∀ᶠ y : ℕ in atTop,
    mass y.primesLE ≤ log (log y)+log (2*exp 4)+1 := by
  filter_upwards [prime_euler_product_log_bounds,eventually_ge_atTop 2] with y h high
  let f (k : ℕ) : ℝ := -(1/((k:ℝ)-1))
  have sub : y.primesLE⊆Ico 2 (y+1) := fun p hp =>
    mem_Ico.mpr ⟨(Nat.prime_of_mem_primesLE hp).two_le,Nat.lt_succ_of_le (Nat.mem_primesLE.mp hp).1⟩
  have diff (p : ℕ) (pp : 2≤p) : f (p+1)-f p=1/((p:ℝ)-1)-1/p := by
    simp [f,sub_eq_add_neg,add_comm]
  have loss : ∑ p∈y.primesLE,(f (p+1)-f p) ≤ 1 := by
    calc
      _ ≤ ∑ p∈Ico 2 (y+1),(f (p+1)-f p) := by
        apply sum_le_sum_of_subset_of_nonneg sub
        intro p hp _
        rw [diff p (mem_Ico.mp hp).1]
        have gt : (1:ℝ)<p := by exact_mod_cast (mem_Ico.mp hp).1
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
      _ = f (y+1)-f 2 := sum_Ico_sub _ (by omega)
      _ ≤ 1 := by dsimp [f];push_cast;norm_num
  let g (p : ℕ) : ℝ := (1-1/(p:ℝ))⁻¹
  have gp (p : ℕ) (hp : p∈y.primesLE) : 0<g p := by
    have pp : 1<(p:ℝ) := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt
    exact inv_pos.mpr (sub_pos.mpr ((div_lt_one (by linarith)).mpr pp))
  have logs := log_le_log (Finset.prod_pos gp) h.2
  rw [log_prod (fun p hp => (gp p hp).ne'),log_mul (by positivity) (log_pos (by exact_mod_cast (show 1<y by omega))).ne'] at logs
  have bound : mass y.primesLE ≤ ∑ p∈y.primesLE, (log (g p)+(f (p+1)-f p)) := by
    refine sum_le_sum fun p hp => ?_
    have pr := Nat.prime_of_mem_primesLE hp
    have v := one_sub_inv_le_log_of_pos (gp p hp)
    simp only [g,inv_inv,sub_sub_cancel] at v
    rw [diff p pr.two_le,Nat.totient_prime pr,Nat.cast_sub pr.one_le,Nat.cast_one]
    linarith
  rw [sum_add_distrib] at bound
  linarith

theorem sample_mass_upper : ∀ᶠ x : ℕ in atTop,
    mass (sampleCut x).primesLE ≤ loglogN x+log (2*exp 4)+1 := by
  have top : Tendsto sampleCut atTop atTop := tendsto_nat_floor_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/8)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [top.eventually mass_upper,top.eventually_ge_atTop 2,eventually_ge_atTop 2] with x hi hy hx
  have xp : 1≤(x:ℝ) := by exact_mod_cast (show 1≤x by omega)
  have ylow : 1<(sampleCut x:ℝ) := by exact_mod_cast (show 1<sampleCut x by omega)
  have le : (sampleCut x:ℝ) ≤ x := (Nat.floor_le (rpow_nonneg (by positivity) _)).trans
    (by simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le xp (by norm_num : (1/8:ℝ)≤1)))
  have l := log_le_log (log_pos ylow) (log_le_log (by linarith) le)
  dsimp [loglogN]
  linarith

#print axioms mass_upper
#print axioms sample_mass_upper
end
end CunninghamChain.PrivateFactors
