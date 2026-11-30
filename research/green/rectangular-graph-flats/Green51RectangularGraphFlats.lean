import Green51OddDimensionThreshold

/-! # Typical affine dimension and density for odd-dimensional graph sumsets -/

open scoped Pointwise

open Finset Filter Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles
open scoped Classical Pointwise Topology
namespace Green51RectangularGraphFlats
local notation "F" => ZMod 2

theorem rectangular_sample (E : ∀ m : ℕ, Cube (2*m+1) ≃ₗ[F] Cube (m+1)×Cube m) {ε : ℝ} (he : 0<ε) :
    Tendsto (fun m => fraction (univ.filter fun f : Cube (m+1) → Cube m =>
      ε≤|density (E m).toEquiv f-(1-Real.exp (-1))| ∨
      ε≤|(odd_rank (E m) f:ℝ)/(Nat.log 2 (2*m+1):ℝ)-1|)) atTop (𝓝 0) := by
  classical
  have grow : Tendsto (fun m : ℕ => 2*m+1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro k
    filter_upwards [eventually_ge_atTop k] with m hm
    omega
  have small := (Green51BirthdayFlatBound.secondary_ratio.comp grow).eventually_lt_const he
  have high := odd_joint E he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds high
  · exact Eventually.of_forall fun _ => fraction_nonneg _
  · filter_upwards [small,(Green51BirthdayFlatBound.log_grows.comp grow).eventually_ge_atTop 1] with m ratio pos
    let L := Nat.log 2 (2*m+1)
    let J := Nat.log 2 (L+1)
    have lp : 0<(L:ℝ) := by exact_mod_cast (pos : 1≤L)
    change (4*(J:ℝ)+36)/(L:ℝ)<ε at ratio
    have er := (div_lt_iff₀ lp).mp ratio
    apply fraction_mono
    intro f hf
    by_contra out
    have good : |density (E m).toEquiv f-(1-Real.exp (-1))|<ε ∧
        L-2≤odd_rank (E m) f ∧ odd_rank (E m) f≤L+J+14 := by
      have h := (show f∉odd_bad (E m) ε from out)
      simpa only [odd_bad,block_dim,mem_filter,mem_univ,true_and,not_or,not_le,not_lt,cut_dim,
        Nat.add_assoc] using h
    have lo : L≤odd_rank (E m) f+2 := by omega
    have lo' : (L:ℝ) ≤ (odd_rank (E m) f:ℝ)+2 := by exact_mod_cast lo
    have hi : (odd_rank (E m) f:ℝ)≤(L:ℝ)+(J:ℝ)+14 := by exact_mod_cast good.2.2
    rcases (mem_filter.mp hf).2 with far|far
    · exact (not_lt_of_ge far) good.1
    · apply (not_lt_of_ge far)
      change |(odd_rank (E m) f:ℝ)/(L:ℝ)-1|<ε
      rw [abs_lt]
      constructor
      · rw [lt_sub_iff_add_lt',lt_div_iff₀ lp]
        nlinarith [show 0≤(J:ℝ) by positivity]
      · rw [sub_lt_iff_lt_add,div_lt_iff₀ lp]
        nlinarith [show 0≤(J:ℝ) by positivity]

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.rectangular_sample
