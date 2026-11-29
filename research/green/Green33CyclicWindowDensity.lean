import Green33FourOrderWindows

/-! Count only the cyclic orders divisible by four immediately below k²/2.
The denominator counts all arithmetic candidates in this window. -/
namespace Green33TraceParity
open Finset Filter
open scoped Topology Classical Pointwise

def cyclicFour (k n:ℕ):Prop := ∃ q:ℕ+,q.val=4*n ∧ ∃ A:Finset (ZMod q),A+A=univ ∧ A.card=k
noncomputable def cyclicCandidates (k m:ℕ):ℕ :=
  ((range m).filter fun i=>cyclicFour k (k^2/8-m+i)).card

theorem cyclic_candidates_bound {ε:ℝ} (ep:0 < ε) :
    ∃ c:ℝ,0 < c ∧ ∃ L:ℕ,∀ k m:ℕ,L ≤ k → L ≤ m → (m:ℝ) ≤ c*Real.sqrt k →
      (cyclicCandidates k m:ℝ) ≤ ε*m := by
  obtain ⟨c,cp,L,cap⟩:=four_order_windows ep
  refine ⟨c/2,by positivity,(L+1)^2+L+1,?_⟩
  intro k m big long small
  let r:=Nat.sqrt k
  have nb:(L+1)^2 ≤ k := by omega
  have large:L+1 ≤ r := Nat.le_sqrt.mpr (by simpa only [pow_two] using nb)
  have lr:1 ≤ r:=by omega
  have sn:Real.sqrt k < (r:ℝ)+1 := by
    dsimp only [r];rw [←Real.nat_floor_real_sqrt_eq_nat_sqrt]
    exact Nat.lt_floor_add_one _
  have kr:(1:ℝ) ≤ r:=by exact_mod_cast lr
  have ratio:Real.sqrt k ≤ 2*r:=by linarith only [sn,kr]
  have rm:(m:ℝ) ≤ c*r := by nlinarith only [small,mul_le_mul_of_nonneg_left ratio cp.le]
  have subs:((range m).filter fun i=>cyclicFour k (k^2/8-m+i))⊆
      (range m).filter fun i=>fourWitness r m (k^2/8-m+i) := by
    intro i hi
    obtain ⟨idx,q,order,A,full,size⟩:=mem_filter.mp hi
    let dv:4∣q.val:=order ▸ dvd_mul_right ..
    apply mem_filter.mpr
    refine ⟨idx,ZMod q,inferInstance,inferInstance,inferInstance,A,full,?_,?_,?_,
      (ZMod.castHom dv (ZMod 4)).toAddMonoidHom,ZMod.castHom_surjective dv⟩
    · rwa [ZMod.card]
    · rw [size];simpa [r,pow_two] using Nat.sqrt_le k
    · rw [size,ZMod.card];change k^2 ≤ 2*q.val+(8*m+7);rw [order];omega
  exact (Nat.cast_le.mpr (card_le_card subs)).trans
    (cap r m (k^2/8-m) (by omega) (by omega) rm)

/-- For every m(k) tending to infinity more slowly than √k, the fraction of
the m(k) candidate multiples of four that support a cyclic basis of size k
tends to zero. This conditions on each k before taking the limit. -/
theorem cyclic_window_density (m:ℕ→ℕ) (long:Tendsto m atTop atTop)
    (small:Tendsto (fun k:ℕ=>(m k:ℝ)/Real.sqrt k) atTop (𝓝 0)) :
    Tendsto (fun k:ℕ=>(cyclicCandidates k (m k):ℝ)/m k) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨c,cp,L,cap⟩:=cyclic_candidates_bound (show 0 < ε/2 by positivity)
  filter_upwards [eventually_ge_atTop (max 1 L),long.eventually_ge_atTop (max 1 L),
    small.eventually_lt_const cp] with k big large thin
  have kp:(0:ℝ) < k:=by exact_mod_cast (show 0 < k by omega)
  have mp:(0:ℝ) < m k:=by exact_mod_cast (show 0 < m k by omega)
  have h:=cap k (m k) ((le_max_right ..).trans big) ((le_max_right ..).trans large)
    ((div_lt_iff₀ (Real.sqrt_pos.mpr kp)).mp thin).le
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) mp.le)]
  apply (div_lt_iff₀ mp).mpr
  exact h.trans_lt (mul_lt_mul_of_pos_right (by linarith only [ep]) mp)

#print axioms cyclic_candidates_bound
#print axioms cyclic_window_density
end Green33TraceParity
