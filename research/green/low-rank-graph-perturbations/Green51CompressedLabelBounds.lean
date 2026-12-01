import Green51CompressedFibreExponent
import Green51NeutralTowerRestriction

/-! # Bounds for each active value of a linear perturbation -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51ReducedTrace Green51ReciprocalCubes Green53PolynomialColours
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def labelSet (L : K →ₗ[F] K) : Finset K := univ.image L

noncomputable def labelMean (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b y : K) : ℝ :=
  (cellSum L (fun x : K => additive (phase y b x)*additive (tower (r+1) c x)) y:ℝ)/(Fintype.card K:ℝ)

noncomputable def compressedMean (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b : K) : ℝ :=
  ((∑ x : K,additive (tower (r+1) c x+phase (L x) b x):ℤ):ℝ)/(Fintype.card K:ℝ)

theorem label_nonempty (L : K →ₗ[F] K) : (0:K)∈labelSet L := mem_image.mpr ⟨0,mem_univ _,map_zero L⟩

theorem sum_labels (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b : K) :
    compressedMean r c L b=∑ y∈labelSet L,labelMean r c L b y := by
  classical
  unfold labelMean compressedMean
  rw [←sum_div,←Int.cast_sum]
  congr 2
  unfold cellSum
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp only [additive_sum]
  rw [sum_eq_single (L x)]
  · rw [if_pos rfl,mul_comm]
  · intro y _ different
    exact if_neg different.symm
  · exact fun outside => False.elim (outside (mem_image_of_mem _ (mem_univ x)))

theorem label_budget (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b y : K) (active : y≠0 ∨ b≠0) :
    (Fintype.card K:ℝ)*|labelMean r c L b y|^(2^(r+1+2)) ≤ (4+2*(zeroCost (r+1):ℝ))^2 := by
  classical
  let _ : Finite (Module.Dual F K) := Finite.of_injective (fun l : Module.Dual F K => (l : K → F)) DFunLike.coe_injective
  let _ : Fintype (Module.Dual F K) := Fintype.ofFinite _
  exact fibre_square_budget L (fun x => Algebra.trace F K (tower (r+1) c x)) (r+1)
    (fun l => tower_twist_degree r c (l.comp L)) y active

theorem active_label_small (r : ℕ) (c : ℕ → K) (L : K →ₗ[F] K) (b y : K) (active : y≠0 ∨ b≠0)
    {ε : ℝ} (pos : 0 ≤ ε) (scale : ((labelSet L).card:ℝ)^(2^(r+1+2))*(4+2*(zeroCost (r+1):ℝ))^2 ≤
      ε^(2^(r+1+2))*(Fintype.card K:ℝ)) :
    |labelMean r c L b y| ≤ ε/((labelSet L).card:ℝ) := by
  have count : 0 < ((labelSet L).card:ℝ) := by exact_mod_cast card_pos.mpr ⟨0,label_nonempty L⟩
  have q : 0 < (Fintype.card K:ℝ) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ count]
  apply le_of_pow_le_pow_left₀ (by positivity : 2^(r+1+2)≠0) pos
  rw [mul_pow]
  apply le_of_mul_le_mul_right (a := (Fintype.card K:ℝ)) _ q
  have raw := mul_le_mul_of_nonneg_left (label_budget r c L b y active)
    (show 0 ≤ ((labelSet L).card:ℝ)^(2^(r+1+2)) by positivity)
  apply le_trans _ scale
  convert raw using 1 <;> ring

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.label_nonempty
#print axioms Green51CompressedCubicRows.sum_labels
#print axioms Green51CompressedCubicRows.label_budget
#print axioms Green51CompressedCubicRows.active_label_small
