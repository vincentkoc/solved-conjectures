import Green51LargeQuotientDouble
import Green51CoordinateExcess

/-! # Shattering and linear images at the sparse Green 51 plateau -/
open Finset Module Green51QuotientCover Green51Shattering
open scoped Classical Pointwise FinsetFamily
namespace Green51QuotientExamples
local notation "F" => ZMod 2

/-- The same example attains Green's guarantee and has exponentially many excess
shattered sets in every linear coordinate system. -/
theorem projected_plateau (n : ℕ) (hn : 200 ≤ n) :
    ∃ A : Finset (Cube n), A.card = 2^((n+2)/4) ∧
      maxCosetDim F (Cube n) (↑(A+A) : Set (Cube n)) =
        Green51.guaranteedMaxCosetDim n (A.dens:ℝ) ∧
      Green51.guaranteedMaxCosetDim n (A.dens:ℝ) = 2 ∧
      (∃ P : Cube n →ₗ[F] Cube (quotientBits n), (A+A).image P = univ) ∧
      ∀ E : Cube n ≃ₗ[F] Cube n, n < 10*(supports ((A+A).image E)).vcDim ∧
        (A+A).card + 2^(n/10-2) ≤ (supports ((A+A).image E)).shatterer.card := by
  obtain ⟨A,size,flat,card,q,_⟩ := sparse_witness n (by omega)
  have dens : (A.dens:ℝ) = (2:ℝ)^((n+2)/4)/2^n := by
    rw [nnratCast_dens,size]
    simp [Cube,Fintype.card_pi]
  have win : Green51.guaranteedMaxCosetDim n (A.dens:ℝ) = 2 := by
    apply Green51BCHCompression.plateau (by omega) _ dens.le
    rw [dens,div_lt_div_iff_of_pos_right (by positivity)]
    simpa only [pow_one] using (show (2:ℝ)^1 < 2^((n+2)/4) from
      pow_lt_pow_right₀ (by norm_num) (by omega))
  refine ⟨A,size,flat.trans win.symm,win,q,?_⟩
  have big : 2^(2*((n+2)/4)-2) ≤ (A+A).card := by
    rw [card,size]
    exact (pair_bits _ (by omega)).1
  intro E
  have card' := card_image_of_injective (A+A) E.injective
  exact ⟨many_directions hn _ (card'.symm ▸ big),rotated_excess hn _ big flat.le E⟩

end Green51QuotientExamples
#print axioms Green51QuotientExamples.projected_plateau
