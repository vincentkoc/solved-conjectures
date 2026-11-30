import Green51WeightedFlatFrequency
import Green51ThresholdPowerRoom

/-! # Union bound over the signed target flats -/

open scoped Pointwise

open Finset Green53BasisHoles Green51SparseFlatMatchings Green51TypicalGraphDoubles Green51RectangularGraphFlats Green51PopularGraphDimensions
namespace Green51PolynomialPopularFlats
open scoped Classical Pointwise
local notation "F" => ZMod 2

noncomputable def above_level {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (k h : ℕ) :
    Finset (Cube x→Cube m) := univ.filter fun f => k<popular_rank E.toAddEquiv f h

theorem rank_of_avoided_targets {n k : ℕ} (D : Finset (Cube n))
    (no : ∀ U∈Green51SidonThinning.targets k univ, ¬U⊆D) : maxCosetDim F (Cube n) (↑D:Set _)≤k := by
  rw [maxCosetDim]
  refine csSup_le ⟨0,⊥,by simp,by simp⟩ ?_
  rintro _ ⟨V,sub,rfl⟩
  by_cases vx : ∃ v,v∈V
  · obtain ⟨v,hv⟩ := vx
    by_contra! dim
    have inside : v +ᵥ (V.direction:Set (Cube n))⊆(↑D:Set _) := by
      rintro _ ⟨x,hx,rfl⟩
      apply sub
      simpa [vadd_eq_add,add_comm] using AffineSubspace.vadd_mem_of_mem_direction hx hv
    obtain ⟨U,ut,hit⟩ := Green51SidonThinning.witness_target (subset_univ _) V.direction v dim.le inside
    exact no U ut hit
  · have bot : V=⊥ := by ext x;simp only [AffineSubspace.notMem_bot,iff_false];exact fun h => vx ⟨x,h⟩
    rw [bot,AffineSubspace.direction_bot,finrank_bot];omega

theorem above_cover {n x m : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (k h : ℕ) :
    above_level E k h⊆(Green51SidonThinning.targets k univ).biUnion (fun U => popular_hits E.toAddEquiv U h) := by
  classical
  intro f hf
  simp only [mem_biUnion,popular_hits,mem_filter,mem_univ,true_and]
  by_contra! no
  have cap := rank_of_avoided_targets _ no
  exact (not_lt_of_ge cap) (mem_filter.mp hf).2

theorem above_ordinary {n x m k h : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (hp : 0<h) (cap : block_dim n≤k) :
    above_level E k h⊆large_flats E := by
  intro f hf
  have inc := maxCosetDim_mono F (Cube n) (A:=(↑(popular (sample E.toEquiv f) h):Set _))
    (B:=(↑(sample E.toEquiv f+sample E.toEquiv f):Set _)) (popular_subset _ hp)
  exact mem_filter.mpr ⟨mem_univ _,(cap.trans_lt (mem_filter.mp hf).2).trans_le inc⟩

set_option maxHeartbeats 500000 in
theorem weighted_union {n x m k h r : ℕ} (E : Cube n ≃ₗ[F] Cube x×Cube m) (right : x≤ m+1)
    (thin : 8*k+12≤ m) (power : n*(k+1)+m+2+(m+1)≤ m/2*r) (rp : 0<r) (hp : 0<h)
    (room : 4*r^2*(n*(k+1)+m+2+4*2^k)≤h*(2^k-1)) :
    fraction (above_level E k h)≤((2:ℝ)^m)⁻¹ := by
  classical
  let T := Green51SidonThinning.targets k (univ:Finset (Cube n))
  let d := n*(k+1)
  let W : ℝ := (Fintype.card (Cube m):ℝ)^Fintype.card (Cube x)
  have wp : 0<W := by dsimp [W];positivity
  have ct : T.card≤2^d := Green51SidonThinning.target_count ..
  have bound := (card_le_card (above_cover E k h)).trans card_biUnion_le
  have union : fraction (above_level E k h)≤∑ U∈T, fraction (popular_hits E.toAddEquiv U h) := by
    unfold fraction;rw [←sum_div];apply div_le_div_of_nonneg_right _ wp.le;exact_mod_cast bound
  have s : (2:ℝ)^(d+m+2)*fraction (above_level E k h)≤T.card*2 := calc
    _ ≤ (2:ℝ)^(d+m+2)*∑ U∈T, fraction (popular_hits E.toAddEquiv U h) := mul_le_mul_of_nonneg_left union (by positivity)
    _ = ∑ U∈T, (2:ℝ)^(d+m+2)*fraction (popular_hits E.toAddEquiv U h) := mul_sum ..
    _ ≤ ∑ _U∈T, (2:ℝ) := sum_le_sum fun U ut => weighted_flat E right thin power rp hp room ut
    _ = _ := by simp
  have real : (T.card:ℝ)≤(2:ℝ)^d := by exact_mod_cast ct
  rw [pow_add,pow_add] at s
  rw [←one_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left (a:=((2:ℝ)^d)) _ (by positivity)
  have pos := fraction_nonneg (above_level E k h)
  nlinarith only [s,real,mul_nonneg (show 0≤(2:ℝ)^d by positivity)
      (mul_nonneg (show 0≤(2:ℝ)^m by positivity) pos)]

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.above_level
#print axioms Green51PolynomialPopularFlats.rank_of_avoided_targets
#print axioms Green51PolynomialPopularFlats.above_cover
#print axioms Green51PolynomialPopularFlats.above_ordinary
#print axioms Green51PolynomialPopularFlats.weighted_union
