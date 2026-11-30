import Green40RedundancyLift

/-! # Normalized minimum binary covering lengths on redundancy classes -/

open Filter Topology Green40 Green33BinaryDirections Green40OptimalRedundancy
  Green40RedundancyLift Green40SyndromeColumnLift
open scoped Classical

namespace Green40ResidueLengthLimits

/-- Minimum length at a prescribed redundancy and covering radius at most R. -/
noncomputable def shortest (R d : ℕ) := sInf {N : ℕ | Admits R N d}

theorem shortest_admits {R : ℕ} (hR : 0 < R) (d : ℕ) : Admits R (shortest R d) d := by
  apply Nat.sInf_mem (s:={N : ℕ | Admits R N d})
  refine ⟨Fintype.card (Cube d),admits_of_columns (R:=R) (d:=d) (id : Cube d → Cube d) ?_ ?_⟩
  · intro z
    exact ⟨{z},by simp only [Finset.card_singleton]; omega,by simp⟩
  · rw [Nat.card_eq_fintype_card,cube_card]

theorem shortest_le {R N d : ℕ} (h : Admits R N d) : shortest R d ≤ N := Nat.sInf_le h

theorem seed_bound {R d m : ℕ} (hR : 0 < R) (hm : 0 < m) (h : shortest R d+R ≤ 2^m) :
    shortest R (d+R*m)+R ≤ (shortest R d+R)*2^m := by
  have bound := shortest_le (lift_admits (shortest_admits hR d) hm h)
  have room : R ≤ (shortest R d+R)*2^m := by
    exact (Nat.le_add_left R _).trans (Nat.le_mul_of_pos_right _ (by positivity))
  omega

noncomputable def shifted (R j k : ℕ) : ℝ := ((shortest R (j+R*k) : ℝ)+R)/2^k

/-- Infimum over finite seeds in a specified class. -/
noncomputable def coefficient (R j : ℕ) : ℝ := sInf (Set.range (shifted R j))

theorem eventually_le_seed {R : ℕ} (hR : 0 < R) (j k : ℕ) :
    ∀ᶠ n in atTop, shifted R j n ≤ shifted R j k := by
  let N := shortest R (j+R*k)
  filter_upwards [eventually_ge_atTop (k+N+R+1)] with n hn
  let m := n-k
  have hm : 0 < m := by dsimp [m]; omega
  have hn' : n=k+m := by dsimp [m]; omega
  have room : N+R ≤ 2^m := by
    have : N+R ≤ m := by dsimp [m]; omega
    exact this.trans (Nat.lt_two_pow_self.le)
  have bound := seed_bound (d:=j+R*k) hR hm room
  rw [hn']
  unfold shifted
  rw [Nat.mul_add,←Nat.add_assoc,pow_add]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have b : (shortest R (j+R*k+R*m) : ℝ)+R ≤ ((shortest R (j+R*k) : ℝ)+R)*2^m := by exact_mod_cast bound
  nlinarith [mul_nonneg (sub_nonneg.mpr b) (show (0:ℝ) ≤ 2^k by positivity)]

theorem shifted_tendsto {R : ℕ} (hR : 0 < R) (j : ℕ) :
    Tendsto (shifted R j) atTop (𝓝 (coefficient R j)) := by
  have low : BddBelow (Set.range (shifted R j)) := by
    refine ⟨0,?_⟩
    rintro _ ⟨k,rfl⟩
    unfold shifted
    positivity
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Filter.Eventually.of_forall fun k => ha.trans_le (csInf_le low (Set.mem_range_self k))
  · intro a ha
    obtain ⟨_,⟨k,rfl⟩,hk⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) ha
    filter_upwards [eventually_le_seed hR j k] with n hn using hn.trans_lt hk

theorem normalized_tendsto {R : ℕ} (hR : 0 < R) (j : ℕ) :
    Tendsto (fun k => (shortest R (j+R*k) : ℝ)/2^k) atTop (𝓝 (coefficient R j)) := by
  have decay : Tendsto (fun k : ℕ => (R : ℝ)/2^k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have lim := (shifted_tendsto hR j).sub decay
  simpa [shifted,add_div] using lim

#print axioms shortest_admits
#print axioms seed_bound
#print axioms eventually_le_seed
#print axioms shifted_tendsto
#print axioms normalized_tendsto
end Green40ResidueLengthLimits
