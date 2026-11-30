import MahlerRealRootFactors

/-! A finite arithmetic-geometric mean bound for complementary root factors. -/
noncomputable section
open Finset Real
namespace LehmerMahlerMeasureProblem.RealRootBounds

theorem complementary_products {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (u : ι → ℝ) (hu : ∀ i ∈ s, 0 ≤ u i) (h1 : ∀ i ∈ s, u i ≤ 1) :
    (∏ i ∈ s, u i)^((s.card:ℝ)⁻¹) + (∏ i ∈ s, (1-u i))^((s.card:ℝ)⁻¹) ≤ 1 := by
  let w : ℝ := (s.card:ℝ)⁻¹
  have card : 0 < (s.card:ℝ) := by exact_mod_cast hs.card_pos
  have wn : 0 ≤ w := by dsimp [w]; positivity
  have norm : ∑ _i ∈ s, w = 1 := by simp [w,card.ne']
  have vc : ∀ i ∈ s, 0 ≤ 1-u i := fun i hi => sub_nonneg.mpr (h1 i hi)
  have h := Real.geom_mean_le_arith_mean_weighted s (fun _ => w) u (fun _ _ => wn) norm hu
  have hc := Real.geom_mean_le_arith_mean_weighted s (fun _ => w) (fun i => 1-u i) (fun _ _ => wn) norm vc
  rw [←Real.finsetProd_rpow s u hu w,←Real.finsetProd_rpow s _ vc w]
  apply (add_le_add h hc).trans
  rw [←Finset.sum_add_distrib]
  exact (Finset.sum_congr rfl fun i _ => show w*u i+w*(1-u i)=w by ring).trans_le norm.le

#print axioms LehmerMahlerMeasureProblem.RealRootBounds.complementary_products
end LehmerMahlerMeasureProblem.RealRootBounds
end

/-! Combining the two integer product bounds on a specified nonempty set of real roots. -/
noncomputable section
open Real Finset
namespace LehmerMahlerMeasureProblem.RealRootBounds

theorem signature_quadratic {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → ℂ) (s : Finset ι) (hs : s.Nonempty)
    (realRoots : ∀ i ∈ s, ∃ x : ℝ, z i = (x:ℂ))
    (M : ℝ) (pos : 0<M) (rad : 1 ≤ M^2*∏ i, radial (z i))
    (err : 1 ≤ M^2*∏ i, defect (z i)) :
    let w := (s.card:ℝ)⁻¹
    let T := (M^2)^w
    let B := ((2:ℝ)^(sᶜ.card))^w
    1 + T/B ≤ T^2 := by
  classical
  let w := (s.card:ℝ)⁻¹
  let T := (M^2)^w
  let B := ((2:ℝ)^(sᶜ.card))^w
  let U := (∏ i ∈ s, radial (z i))^w
  let V := (∏ i ∈ s, defect (z i))^w
  have wn : 0 ≤ w := by dsimp [w];positivity
  have tn : 0<T := Real.rpow_pos_of_pos (sq_pos_of_pos pos) w
  have bn : 0<B := by dsimp [B]; positivity
  have rr (t : Finset ι) : 0 ≤ ∏ i ∈ t,radial (z i) := prod_nonneg fun i _ => (radial_mem _).1
  have dd (t : Finset ι) : 0 ≤ ∏ i ∈ t,defect (z i) := prod_nonneg fun i _ => (defect_bound _).1
  have outsideR : (∏ i ∈ sᶜ,radial (z i)) ≤ 1 := by
    calc _ ≤ ∏ _i ∈ sᶜ,(1:ℝ) := prod_le_prod (fun i _ => (radial_mem _).1) (fun i _ => (radial_mem _).2)
         _ = 1 := by simp
  have outsideD : (∏ i ∈ sᶜ,defect (z i)) ≤ 2^sᶜ.card := by
    calc _ ≤ ∏ _i ∈ sᶜ,(2:ℝ) := prod_le_prod (fun i _ => (defect_bound _).1) (fun i _ => (defect_bound _).2)
         _ = _ := by simp
  rw [←s.prod_mul_prod_compl] at rad err
  have insideR : 1 ≤ M^2*∏ i ∈ s, radial (z i) := by
    apply rad.trans
    gcongr
    simpa using mul_le_mul_of_nonneg_left outsideR (rr s)
  have insideD : 1 ≤ (M^2 * (2:ℝ)^sᶜ.card)*(∏ i ∈ s,defect (z i)) := by
    calc _ ≤ M^2*((∏ i ∈ s, defect (z i))*∏ i ∈ sᶜ,defect (z i)) := err
         _ ≤ M^2*((∏ i ∈ s, defect (z i))*2^sᶜ.card) := by gcongr;exact dd s
         _ = _ := by ring
  have hU : 1 ≤ T*U := by
    have h := Real.rpow_le_rpow zero_le_one insideR wn
    simpa only [Real.one_rpow,Real.mul_rpow (sq_nonneg M) (rr s),T,U] using h
  have hV : 1 ≤ T*B*V := by
    have h := Real.rpow_le_rpow zero_le_one insideD wn
    have pw : 0 ≤ (2:ℝ)^sᶜ.card := by positivity
    rw [Real.one_rpow,Real.mul_rpow (mul_nonneg (sq_nonneg M) pw) (dd s),
      Real.mul_rpow (sq_nonneg M) pw] at h
    exact h
  have sumBound : U^2+V ≤ 1 := by
    have h := complementary_products s hs (fun i => (radial (z i))^2)
      (fun i _ => sq_nonneg _) (fun i _ => by
        have b := radial_mem (z i)
        nlinarith only [mul_self_le_mul_self b.1 b.2])
    have repl : (∏ i ∈ s,(1-(radial (z i))^2))=∏ i ∈ s,defect (z i) := by
      apply prod_congr rfl
      intro i hi
      obtain ⟨x,hx⟩ := realRoots i hi
      rw [hx,defect_real]
    rw [repl,Finset.prod_pow] at h
    have move (a : ℝ) (ha : 0 ≤ a) : (a^2)^w=(a^w)^2 := by
      rw [sq,sq,Real.mul_rpow ha ha]
    simpa only [move _ (rr s),U,V,w] using h
  have sqU := mul_self_le_mul_self zero_le_one hU
  have tb : T/B ≤ T^2*V := (div_le_iff₀ bn).mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hV tn.le])
  have budget := mul_le_mul_of_nonneg_left sumBound (sq_nonneg T)
  change 1+T/B ≤ T^2
  nlinarith only [sqU,tb,budget]

#print axioms LehmerMahlerMeasureProblem.RealRootBounds.signature_quadratic
end LehmerMahlerMeasureProblem.RealRootBounds
end
