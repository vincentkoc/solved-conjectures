import Green51ConditionalIdentificationLimit

/-! # Conditional mean success of the adaptive identification experiment -/

open scoped Pointwise

namespace Green51AdaptiveFlatIdentification
open Filter Finset Real Green53BasisHoles Green39WeightedSubsetAverage Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow Green51GrowingOmissionLaw Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51HiddenFlatSampling Green51ConditionalPlaneRanks
open scoped Classical Pointwise Topology

theorem physical_unique_unit {n : ℕ} (h : ℕ) (A : Finset (Cube (n+2))) :
    physicalUnique h A∈Set.Icc (0:ℝ) 1 := by
  let s := fun S : ↥(surviving A) => S.val
  let B := univ.filter (fun a : Fin h → Cube (n+2) => (votes s a).card=1)
  have sum := first_votes h s
  have sizes (u : ↥(surviving A)) : (s u).card=2*2^n := survivor_size A u
  simp [sizes,nsmul_eq_mul] at sum
  have le : B.card≤(contained 1 A)*(2*2^n)^h := by
    change B.card≤(surviving A).card*(2*2^n)^h
    rw [←sum]
    dsimp [B]
    rw [card_filter]
    exact sum_le_sum (fun a _ => by split <;> omega)
  change 0≤(B.card:ℝ)/((contained 1 A:ℝ)*(2*2^n)^h) ∧ _≤1
  constructor
  · positivity
  · apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast le

theorem rankLimit_unit (c : ℕ) : rankLimit c∈Set.Icc (0:ℝ) 1 := by
  refine ⟨(product_pos c).le,le_of_tendsto' (product_limit c) (fun n => ?_)⟩
  unfold finiteProduct
  exact prod_le_one (fun i _ => sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))) (fun i _ => sub_le_self _ (show 0≤(1/2:ℝ)^(c+1+i) by positivity))

noncomputable def jointSuccess (n c : ℕ) (p : ℝ) := Green51GrowingOmissionLaw.expect p (univ : Finset (Cube (n+2)))
  (fun A => if 0< contained 1 A then readout c A else 0)

theorem mean_sandwich (n c : ℕ) (p : Set.Icc (0:ℝ) 1) {ε : ℝ} (ep : 0<ε) :
    (rankLimit c-ε)*present n 1 p-mistakes n c p ε≤ jointSuccess n c p ∧
    jointSuccess n c p≤(rankLimit c+ε)*present n 1 p+mistakes n c p ε := by
  let Z := fun A : Finset (Cube (n+2)) => 0< contained 1 A
  let B := fun A : Finset (Cube (n+2)) => Z A ∧ ε≤|readout c A-rankLimit c|
  let I := fun P : Prop => if P then (1:ℝ) else 0
  have bound (A : Finset (Cube (n+2))) :
      (rankLimit c-ε)*I (Z A)-I (B A)≤(if Z A then readout c A else 0) ∧
      (if Z A then readout c A else 0)≤(rankLimit c+ε)*I (Z A)+I (B A) := by
    have v := physical_unique_unit (bits A+c) A
    change 0≤ readout c A ∧ readout c A≤1 at v
    have r := rankLimit_unit c
    by_cases hit : Z A
    · by_cases err : ε≤|readout c A-rankLimit c|
      · simp only [I,B,hit,err,true_and,if_true,mul_one]
        constructor <;> linarith [v.1,v.2,r.1,r.2]
      · have near := abs_lt.mp (lt_of_not_ge err)
        simp only [I,B,hit,err,true_and,if_false,if_true,mul_one,sub_zero,add_zero]
        constructor <;> linarith [near.1,near.2]
    · simp [I,B,hit]
  change (rankLimit c-ε)*Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => I (Z A))-Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => I (B A))≤_ ∧ _≤
    (rankLimit c+ε)*Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => I (Z A))+Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => I (B A))
  rw [sub_eq_add_neg,←expect_scale,←expect_scale]
  constructor
  · have minus : -Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => I (B A))=Green51GrowingOmissionLaw.expect (p:ℝ) univ (fun A => (-1)*I (B A)) := by rw [expect_scale];ring
    rw [minus,←expect_add]
    exact avg_mono p.2.1 (sub_nonneg.mpr p.2.2) _ (fun A _ => by simpa only [neg_one_mul,←sub_eq_add_neg] using (bound A).1)
  · rw [←expect_add]
    exact avg_mono p.2.1 (sub_nonneg.mpr p.2.2) _ (fun A _ => (bound A).2)

theorem mean_identification (c : ℕ) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget 1 n)/sqrt (flatTarget 1 n)) atTop (𝓝 x)) :
    Tendsto (fun n => jointSuccess n c (p n)/present n 1 (p n)) atTop (𝓝 (rankLimit c)) := by
  have occ : Tendsto (fun n => present n 1 (p n)) atTop (𝓝 (normalCDF (-x))) :=
    (gaussian_readout (by decide : 0<1) p center).congr' (Eventually.of_forall fun n => (present_eq (by omega : 1< n+2) (p n)).symm)
  rw [Metric.tendsto_nhds]
  intro ε ep
  have half : 0<ε/2 := by linarith
  have small := (conditional_mistakes c half p center).eventually (gt_mem_nhds half)
  filter_upwards [occ.eventually (lt_mem_nhds (Green51AffineCountConcentration.cdf_positive (-x))),small] with n pos hn
  have s := mean_sandwich n c (p n) half
  change mistakes n c (p n) (ε/2)/present n 1 (p n)<ε/2 at hn
  change dist (jointSuccess n c (p n)/present n 1 (p n)) (rankLimit c)<ε
  rw [Real.dist_eq,abs_lt]
  rw [div_lt_iff₀ pos] at hn
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]
    linarith only [s.1,hn]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    linarith only [s.2,hn]

end Green51AdaptiveFlatIdentification

#print axioms Green51AdaptiveFlatIdentification.physical_unique_unit
#print axioms Green51AdaptiveFlatIdentification.rankLimit_unit
#print axioms Green51AdaptiveFlatIdentification.mean_sandwich
#print axioms Green51AdaptiveFlatIdentification.mean_identification
