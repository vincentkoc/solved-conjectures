import Green51RowTailTransfer

/-! # Probability of any large affine subspace in a rectangular graph double -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles
namespace Green51RectangularGraphFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def large_flats {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) : Finset (Cube x→Cube m) :=
  univ.filter fun f => block_dim n < maxCosetDim F (Cube n) (↑(sample E.toEquiv f+sample E.toEquiv f):Set _)

theorem outside_cover {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) :
    large_flats E⊆(Green51SidonThinning.targets (block_dim n) univ).biUnion (hitting E.toAddEquiv) := by
  classical
  intro f hf
  simp only [mem_biUnion,hitting,mem_filter,mem_univ,true_and]
  by_contra! miss
  have cap : maxCosetDim F (Cube n) (↑(sample E.toEquiv f+sample E.toEquiv f):Set _)≤block_dim n := by
    apply Green51ExponentialDensityRate.dimension_of_direction_bound
    intro W a incl
    by_contra! dim
    obtain ⟨U,hU,hit⟩ := Green51SidonThinning.witness_target (subset_univ _) W a dim incl
    exact miss _ hU hit
  exact (not_lt_of_ge cap) (mem_filter.mp hf).2

theorem global_flat_tail {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (large : 2^40≤n)
    (span : n≤2*m+1) (lower : m≤n) (left : m≤x) (right : x≤ m+1) :
    fraction (large_flats E)≤((2:ℝ)^m)⁻¹ := by
  classical
  let U := Green51SidonThinning.targets (block_dim n) (univ:Finset (Cube n))
  let d := n*(block_dim n+1)
  let W : ℝ := (Fintype.card (Cube m):ℝ)^Fintype.card (Cube x)
  have wp : 0<W := by dsimp [W];positivity
  have ct : U.card≤2^d := Green51SidonThinning.target_count ..
  have raw := (card_le_card (outside_cover E)).trans card_biUnion_le
  have union : fraction (large_flats E)≤∑ a∈U, fraction (hitting E.toAddEquiv a) := by
    unfold fraction
    rw [←sum_div]
    apply div_le_div_of_nonneg_right _ wp.le
    exact_mod_cast raw
  have s : (2:ℝ)^(d+m+3)*fraction (large_flats E)≤U.card*3 := calc
    _ ≤ (2:ℝ)^(d+m+3)*∑ a∈U, fraction (hitting E.toAddEquiv a) := mul_le_mul_of_nonneg_left union (by positivity)
    _ = ∑ a∈U, (2:ℝ)^(d+m+3)*fraction (hitting E.toAddEquiv a) := mul_sum ..
    _ ≤ ∑ _a∈U, (3:ℝ) := sum_le_sum fun a h => single_flat E large span lower left right h
    _ = _ := by simp
  have real : (U.card:ℝ)≤(2:ℝ)^d := by exact_mod_cast ct
  rw [pow_add,pow_add] at s
  rw [←one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a:=((2:ℝ)^d)) _ (by positivity)
  have pos := fraction_nonneg (large_flats E)
  nlinarith only [s,real,pos,mul_nonneg (show 0≤(2:ℝ)^d by positivity)
      (mul_nonneg (show 0≤(2:ℝ)^m by positivity) pos)]

end Green51RectangularGraphFlats

#print axioms Green51RectangularGraphFlats.large_flats
#print axioms Green51RectangularGraphFlats.outside_cover
#print axioms Green51RectangularGraphFlats.global_flat_tail
