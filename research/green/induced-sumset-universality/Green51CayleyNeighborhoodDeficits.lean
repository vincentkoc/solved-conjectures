import Green51SizedWalshMixing
import Green51FiniteSumsetEdgeDensity
import Green51PhysicalGraphPattern

/-! # Neighborhood deficits for each sign of sumset adjacency -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51SlicePoissonHistogram Green51PoissonCayleyMixing Green51PoissonPatternCounts
namespace Green51InducedSumsetUniversality
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

noncomputable def edge_kernel {n : ℕ} (A : Finset (Cube n)) (p : ℝ) (z : Cube n) : ℝ :=
  (if z∈A+A then 1 else 0)-p

theorem edge_kernel_complement {n : ℕ} (A : Finset (Cube n)) (sz : 2≤A.card) (p : ℝ) (z : Cube n) :
    edge_kernel A (1-p) z= -centered_response (atom_test 0) A p z := by
  by_cases h : z∈A+A <;> simp [edge_kernel,centered_response,response,atom_test,zero_iff A sz,h]

theorem finite_spectrum {n s : ℕ} (dim : 2≤n) (sz : 2≤ s) {δ : ℝ}
    (floor : 1≤δ*(2:ℝ)^n) (A : Finset (Cube n)) (mem : A∈Ω n s)
    (good : A∉menu_failures n s 1 (δ*(2:ℝ)^n)) (r : Cube n) :
    |fourier (edge_kernel A (1-miss_fraction n s)) r|≤2*δ*(2:ℝ)^n := by
  let a := direction_tag n
  have nz : a≠0 := tag_nonzero (by omega)
  have large : 3≤Fintype.card (Cube n) := by
    rw [show Fintype.card (Cube n)=2^n by simp [Cube]]
    exact (by decide : 3≤2^2).trans (Nat.pow_le_pow_right (by decide) dim)
  have h := fourier_comparison s large (atom_test 0) (fun j => by unfold atom_test;split_ifs <;> norm_num) A r a nz
    (miss_fraction n s) (T:=δ*(2:ℝ)^n)
    (lt_of_not_ge (fun h => good (mem_filter.mpr ⟨mem,r,0,by simp,h⟩))).le
  rw [average_atom,exact_missing a nz sz,sub_self,abs_zero,mul_zero,add_zero] at h
  have eq : fourier (edge_kernel A (1-miss_fraction n s)) r=
    -fourier (centered_response (atom_test 0) A (miss_fraction n s)) r := by
    simp [Green51PoissonCayleyMixing.fourier,edge_kernel_complement A (sz.trans_eq (mem_powersetCard.mp mem).2.symm)]
  rw [eq,abs_neg];linarith only [h,floor]

theorem signed_jumbled {n : ℕ} (A U V : Finset (Cube n)) (edge : Bool) (p : ℝ) {B : ℝ}
    (bp : 0≤B) (spec : ∀ r,|fourier (edge_kernel A p) r|≤B) :
    ((∑ x∈U,∑ y∈V,relation_weight (ordinary_relation A edge) x y)-
      (U.card:ℝ)*V.card*choose_prob edge p)^2≤B^2*U.card*V.card := by
  have base := sized_rectangle (edge_kernel A p) U V bp spec
  have eq (x y : Cube n) :
      relation_weight (ordinary_relation A edge) x y-choose_prob edge p=
        (if edge then 1 else -1)*edge_kernel A p (x+y) := by
    cases edge <;> by_cases h : x+y∈A+A <;> simp [relation_weight,ordinary_relation,choose_event,choose_prob,edge_kernel,h] <;> ring
  have total : (∑ x∈U,∑ y∈V,relation_weight (ordinary_relation A edge) x y)-
      (U.card:ℝ)*V.card*choose_prob edge p=
      (if edge then 1 else -1)*(∑ x∈U,∑ y∈V,edge_kernel A p (x+y)) := by
    calc _ = ∑ x∈U,∑ y∈V,(relation_weight (ordinary_relation A edge) x y-choose_prob edge p) := by simp [sum_sub_distrib,mul_assoc]
         _ = _ := by simp_rw [eq];simp_rw [mul_sum]
  rw [total,mul_pow]
  cases edge <;> simpa using base

noncomputable def bad_vertices {X : Type*} [Fintype X] (R : X→X→Prop) (V : Finset X) (γ : ℝ) : Finset X :=
  univ.filter fun x => ((V.filter (R x)).card:ℝ)<γ*V.card

theorem deficient_rows {X : Type*} [Fintype X] (R : X→X→Prop) (V : Finset X)
    {p γ η B : ℝ} (ηp : 0<η) (gap : γ+η≤p)
    (mix : ∀ U : Finset X, ((∑ x∈U,∑ y∈V,relation_weight R x y)-(U.card:ℝ)*V.card*p)^2≤
      B^2*U.card*V.card) : ((bad_vertices R V γ).card:ℝ)*V.card*η^2≤B^2 := by
  classical
  let U := bad_vertices R V γ
  let z := (U.card:ℝ)*V.card
  have zp : 0≤z := by dsimp [z];positivity
  by_cases zero : z=0
  · change z*η^2≤B^2;rw [zero,zero_mul];exact sq_nonneg _
  have pos := lt_of_le_of_ne zp (Ne.symm zero)
  let count := ∑ x∈U,∑ y∈V,relation_weight R x y
  have low : count≤γ*z := by
    calc _ ≤ ∑ _x∈U,γ*V.card := by
               apply sum_le_sum;intro x hx
               have h := (mem_filter.mp hx).2.le
               simpa [relation_weight,←sum_filter] using h
         _ = _ := by simp [z];ring
  have bound : η*z≤z*p-count := by nlinarith only [low,mul_le_mul_of_nonneg_right gap zp]
  have sqb := pow_le_pow_left₀ (mul_nonneg ηp.le zp) bound 2
  have mix' : (count-z*p)^2≤B^2*z := by simpa only [z,count,mul_assoc] using mix U
  apply le_of_mul_le_mul_right (a:=z) _ pos
  change (z*η^2)*z≤B^2*z
  calc _ = (η*z)^2 := by ring
       _ ≤ _ := sqb
       _ = (count-z*p)^2 := by ring
       _ ≤ _ := mix'

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.edge_kernel
#print axioms Green51InducedSumsetUniversality.edge_kernel_complement
#print axioms Green51InducedSumsetUniversality.finite_spectrum
#print axioms Green51InducedSumsetUniversality.signed_jumbled
#print axioms Green51InducedSumsetUniversality.bad_vertices
#print axioms Green51InducedSumsetUniversality.deficient_rows
