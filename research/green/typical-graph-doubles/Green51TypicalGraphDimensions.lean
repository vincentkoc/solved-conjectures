import Green51TypicalGraphDoubles

/-! # Logarithmic affine dimensions with probability tending to one -/

open scoped Pointwise

open Finset Filter Green53BasisHoles Green51SparseFlatMatchings
open scoped Classical Topology Pointwise
namespace Green51TypicalGraphDoubles
local notation "F" => ZMod 2

noncomputable def graph_dim {m n : ℕ} (e : Cube n ≃ Cube m×Cube m) (f : Cube m → Cube m) : ℕ :=
  maxCosetDim F (Cube n) (↑(sample e f+sample e f):Set _)

noncomputable def bad_graphs (m : ℕ) (e : Cube (2*m) ≃ Cube m×Cube m) (ε : ℝ) : Finset (Cube m → Cube m) :=
  univ.filter fun f => ε≤|density e f-(1-Real.exp (-(1/2:ℝ)))| ∨
    graph_dim e f<Nat.log 2 (2*m)-3 ∨ cut_dim (2*m)+1<graph_dim e f

theorem flat_fraction (m : ℕ) (large : 2^28≤2*m) (e : Cube (2*m) ≃ Cube m×Cube m) :
    fraction (univ.filter fun f => cut_dim (2*m)+1<graph_dim e f) ≤ ((2:ℝ)^m)⁻¹ := by
  classical
  have c : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
  have hi := dimension_tail m large e
  let U := univ.filter fun f => cut_dim (2*m)+1<graph_dim e f
  change 2^m*U.card ≤ (2^m)^(2^m) at hi
  have real : (2:ℝ)^m*(U.card:ℝ) ≤ ((2:ℝ)^m)^(2^m) := by exact_mod_cast hi
  change (U.card:ℝ)/(Fintype.card (Cube m):ℝ)^Fintype.card (Cube m)≤_
  rw [c,Nat.cast_pow,Nat.cast_ofNat,←one_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith

theorem third_below_limit : (1/3:ℝ)<1-Real.exp (-(1/2:ℝ)) := by
  have ex := Real.add_one_lt_exp (by norm_num : (1/2:ℝ)≠0)
  rw [Real.exp_neg,←one_div]
  have inv : 1/Real.exp (1/2) < (2/3:ℝ) := (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
  linarith

theorem joint_typical (E : ∀ m : ℕ, Cube (2*m) ≃+ Cube m×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (bad_graphs m (E m).toEquiv ε)) atTop (𝓝 0) := by
  classical
  let δ := min ε (1/12)
  let z : ℝ := 1-Real.exp (-(1/2:ℝ))
  have dp : 0<δ := lt_min he (by norm_num)
  have low := square_density E dp
  have up : Tendsto (fun m : ℕ => ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have comb : Tendsto (fun m => fraction (distant (E m).toEquiv z δ)+((2:ℝ)^m)⁻¹) atTop (𝓝 0) := by simpa [z] using low.add up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds comb
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  · filter_upwards [eventually_ge_atTop (2^28)] with m big
    let e := (E m).toEquiv
    let B := distant e z δ
    let U := univ.filter fun f => cut_dim (2*m)+1<graph_dim e f
    have cover : bad_graphs m e ε ⊆ B∪U := by
      intro f hf
      by_cases far : f∈B
      · exact mem_union_left _ far
      apply mem_union_right _
      have near : |density e f-z|<δ := by
        contrapose! far
        simpa [B,distant] using far
      have mass : 2^(2*m)≤2^2*(sample e f+sample e f).card := by
        have lo := (abs_lt.mp near).1
        have almost : (1/4:ℝ)<density e f := by
          dsimp [z] at lo
          linarith [third_below_limit,min_le_right ε (1/12:ℝ)]
        have c : Fintype.card (Cube m)=2^m := by simp [Cube,Fintype.card_pi]
        rw [density,c,Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at almost
        rw [show (2:ℕ)^(2*m)=2^m*2^m by rw [←pow_add];congr 1;omega]
        have rn : (2:ℝ)^m*2^m ≤ 4*((sample e f+sample e f).card:ℝ) := by linarith
        exact_mod_cast rn
      have lb := all_dense_lower (sample e f+sample e f) mass
      change Nat.log 2 (2*m)-3 ≤ graph_dim e f at lb
      have h := (mem_filter.mp hf).2
      simp only [U,mem_filter,mem_univ,true_and]
      rcases h with h|h|h
      · exact False.elim ((not_lt_of_ge h) (near.trans_le (min_le_left ..)))
      · exact False.elim ((not_lt_of_ge lb) h)
      · exact h
    have count := (card_le_card cover).trans (card_union_le B U)
    have sum : fraction (bad_graphs m e ε) ≤ fraction B+fraction U := by
      unfold fraction
      rw [←add_div]
      gcongr
      exact_mod_cast count
    exact sum.trans (add_le_add le_rfl (flat_fraction m (by omega) e))

end Green51TypicalGraphDoubles

#print axioms Green51TypicalGraphDoubles.graph_dim
#print axioms Green51TypicalGraphDoubles.bad_graphs
#print axioms Green51TypicalGraphDoubles.flat_fraction
#print axioms Green51TypicalGraphDoubles.third_below_limit
#print axioms Green51TypicalGraphDoubles.joint_typical
