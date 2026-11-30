import Green51RectangularFlatTails
import Green51BalancedDensityThreshold

/-! # Joint probability for the density and affine dimension in odd ambient dimension -/

open scoped Pointwise

open Finset Filter Green53BasisHoles Green51SparseFlatMatchings
open Green51TypicalGraphDoubles
open scoped Classical Pointwise Topology
namespace Green51RectangularGraphFlats
local notation "F" => ZMod 2

noncomputable def odd_rank {m : ℕ} (E : Cube (2*m+1)≃ₗ[F] Cube (m+1)×Cube m) (f : Cube (m+1)→Cube m) :=
  maxCosetDim F (Cube (2*m+1)) (↑(sample E.toEquiv f+sample E.toEquiv f):Set _)

noncomputable def odd_bad {m : ℕ} (E : Cube (2*m+1)≃ₗ[F] Cube (m+1)×Cube m) (ε : ℝ) :
    Finset (Cube (m+1)→Cube m) := univ.filter fun f => ε≤|density E.toEquiv f-(1-Real.exp (-1))| ∨
      odd_rank E f < Nat.log 2 (2*m+1)-2 ∨ block_dim (2*m+1)<odd_rank E f

theorem half_below : (1/2:ℝ)<1-Real.exp (-1) := by
  have ex := Real.add_one_lt_exp (by norm_num : (1:ℝ)≠0)
  rw [Real.exp_neg,←one_div]
  have inv : 1/Real.exp 1<(1/2:ℝ) := (div_lt_iff₀ (Real.exp_pos _)).mpr (by linarith)
  linarith

theorem odd_joint (E : ∀ m : ℕ, Cube (2*m+1)≃ₗ[F] Cube (m+1)×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (odd_bad (E m) ε)) atTop (𝓝 0) := by
  classical
  let z : ℝ := 1-Real.exp (-1)
  let δ := min ε (z-1/2)
  have dp : 0<δ := lt_min he (sub_pos.mpr half_below)
  have low := odd_density (fun m => (E m).toAddEquiv) dp
  change Tendsto (fun m => fraction (distant (E m).toEquiv z δ)) atTop (𝓝 0) at low
  have up : Tendsto (fun m : ℕ => ((2:ℝ)^m)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have comb : Tendsto (fun m => fraction (distant (E m).toEquiv z δ)+((2:ℝ)^m)⁻¹) atTop (𝓝 0) := by
    simpa only [add_zero] using low.add up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds comb
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  · filter_upwards [eventually_ge_atTop (2^40)] with m big
    let B := distant (E m).toEquiv z δ
    have cover : odd_bad (E m) ε ⊆ B∪large_flats (E m) := by
      intro f hf
      by_cases far : f∈B
      · exact mem_union_left _ far
      apply mem_union_right
      have near : |density (E m).toEquiv f-z|<δ := by contrapose! far;simpa [B,distant] using far
      have mass : 2^(2*m+1)≤2^1*(sample (E m).toEquiv f+sample (E m).toEquiv f).card := by
        have h := (abs_lt.mp near).1
        have almost : (1/2:ℝ)<density (E m).toEquiv f := by linarith [min_le_right ε (z-1/2)]
        have c (i : ℕ) : Fintype.card (Cube i)=2^i := by simp [Cube,Fintype.card_pi]
        rw [density,c,c,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,lt_div_iff₀ (by positivity)] at almost
        rw [show (2:ℕ)^(2*m+1)=2^(m+1)*2^m by rw [←pow_add];congr 1;omega]
        have rn : (2:ℝ)^(m+1)*2^m ≤ 2*((sample (E m).toEquiv f+sample (E m).toEquiv f).card:ℝ) := by linarith
        exact_mod_cast rn
      have lb := all_dense_lower (sample (E m).toEquiv f+sample (E m).toEquiv f) mass
      change Nat.log 2 (2*m+1)-2 ≤ odd_rank (E m) f at lb
      rcases (mem_filter.mp hf).2 with h|h|h
      · exact False.elim ((not_lt_of_ge h) (near.trans_le (min_le_left ..)))
      · exact False.elim ((not_lt_of_ge lb) h)
      · exact mem_filter.mpr ⟨mem_univ _,h⟩
    have count := (card_le_card cover).trans (card_union_le ..)
    have sum : fraction (odd_bad (E m) ε)≤fraction B+fraction (large_flats (E m)) := by
      unfold fraction
      rw [←add_div]
      gcongr
      exact_mod_cast count
    exact sum.trans (add_le_add le_rfl (global_flat_tail (E m) (by omega) (by omega) (by omega) (by omega) (by omega)))

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.odd_rank
#print axioms Green51RectangularGraphFlats.odd_bad
#print axioms Green51RectangularGraphFlats.half_below
#print axioms Green51RectangularGraphFlats.odd_joint
