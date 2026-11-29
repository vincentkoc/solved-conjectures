import Green35WindowValue

/-! The pointwise half-length problem also bounds the finite bin relaxation from below. -/
namespace Green35Window
open MeasureTheory Finset
open scoped Convolution Pointwise ENNReal

private theorem scaled_window {n : ℕ} {p : Fin n → ℝ} {M : ℝ} (cap : WindowCap p M) (r : ℝ) :
    WindowCap (fun i => r*p i) (r^2*M) := by
  intro l h
  have eq : windowMass (fun i => r*p i) l h = r^2 * windowMass p l h := by
    simp only [windowMass,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    split <;> ring
  rw [eq]
  have c := mul_le_mul_of_nonneg_left (cap l h) (sq_nonneg r)
  linarith only [c]

private theorem sq_bound {f : ℝ → ℝ} (hf : MemLp f 2) (hf0 : 0 ≤ f) (t : ℝ) :
    (∫ x, f (t-x)*f x) ≤ ∫ x, f x^2 := by
  have ht := hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)
  have int_t : Integrable (fun x => f (t-x)^2) := ht.integrable_sq
  have sumint : Integrable (fun x => f (t-x)^2 + f x^2) := ht.integrable_sq.add hf.integrable_sq
  calc
    _ ≤ ∫ x, (f (t-x)^2 + f x^2)/2 := by
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall (fun x => mul_nonneg (hf0 _) (hf0 _)))
        (sumint.div_const _) (Filter.Eventually.of_forall fun x => ?_)
      nlinarith [sq_nonneg (f (t-x) - f x)]
    _ = _ := by
      rw [integral_div,integral_add int_t hf.integrable_sq,
        integral_sub_left_eq_self (fun x => f x^2) volume t]
      ring

/-- The lower bin bound holds for the defining nonnegative square-integrable
functions on the entire real line in `Constant1a.C1a`. -/
theorem value_le_half {n : ℕ} (hn : 0 < n) : 2 * value n ≤ Constant1a.C1a := by
  change 2 * value n ≤ sSup halfCoefficients
  have bdd : BddAbove halfCoefficients := by
    obtain ⟨M,_,p,hp,cap⟩ := feasible_nonempty (by decide : 0 < 1)
    exact ⟨_, fun _ hc => half_coefficient_le (by decide : 0<1) (by decide : 0<1) hp cap hc⟩
  apply le_csSup bdd
  intro f hf0 hf
  let I := Set.Icc (-1/4:ℝ) (1/4)
  let J := Set.Icc (-1/2:ℝ) (1/2)
  let peaks : Set ℝ := {v | ∃ t ∈ J, (∫ x, f (t-x)*f x) = v}
  let M := sSup peaks
  have pbdd : BddAbove peaks := ⟨_, fun _ ⟨t,_,eq⟩ => eq ▸ sq_bound hf hf0 t⟩
  have bnd (t : ℝ) (ht : t ∈ J) : (∫ x, f (t-x)*f x) ≤ M := le_csSup pbdd ⟨t,ht,rfl⟩
  have pM : 0 ≤ M := (integral_nonneg (fun x => mul_nonneg (hf0 (0-x)) (hf0 x))).trans
    (bnd 0 (by constructor <;> norm_num))
  let m := ∫ x in (-1/4:ℝ)..(1/4), f x
  have m0 : 0 ≤ m := intervalIntegral.integral_nonneg (by norm_num) fun x _ => hf0 x
  change 2 * value n * m^2 ≤ M
  rcases m0.eq_or_lt with z|mp
  · rw [← z];simpa using pM
  let g := I.indicator f
  have gint : Integrable g := by
    apply (integrable_indicator_iff (μ := volume) (s := I) measurableSet_Icc).mpr
    exact (hf.restrict I).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have g0 (x : ℝ) : 0 ≤ g x := Set.indicator_nonneg (fun x _ => hf0 x) _
  have gf (x : ℝ) : g x ≤ f x := by
    by_cases mem : x ∈ I
    · exact (Set.indicator_of_mem mem _).le
    · simpa [g,Set.indicator_of_notMem mem] using hf0 x
  have gc (t : ℝ) : (g ⋆ g) t ≤ M := by
    by_cases ht : t ∈ J
    · apply le_trans _ (bnd t ht)
      change (∫ x, g x*g (t-x)) ≤ ∫ x, f (t-x)*f x
      have ex := (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf
      refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => mul_nonneg (g0 _) (g0 _)) ex
        (Filter.Eventually.of_forall fun x => ?_)
      dsimp only
      rw [mul_comm (g x)]
      exact mul_le_mul (gf _) (gf _) (g0 _) (hf0 _)
    · suffices z : (g ⋆ g) t = 0 by simpa only [z] using pM
      by_contra nz
      obtain ⟨y,hy,z,hz,eq⟩ := support_convolution_subset_swap (ContinuousLinearMap.lsmul ℝ ℝ)
        (show t ∈ Function.support (g ⋆ g) from nz)
      have mem (s : ℝ) (hs : s ∈ Function.support g) : s ∈ I := by
        by_contra out;exact hs (Set.indicator_of_notMem out _)
      obtain ⟨y1,y2⟩ := mem y hy
      obtain ⟨z1,z2⟩ := mem z hz
      apply ht
      constructor <;> linarith
  obtain ⟨p,hp,hsum,cap⟩ := partition_profile hn gint g0 (-1/4) (d:=1/2) (by norm_num)
    (Filter.Eventually.of_forall gc)
  have sum_m : (∑ i, p i) = m := by
    rw [hsum,show (-1/4:ℝ)+1/2=1/4 by norm_num]
    dsimp only [m,g]
    rw [intervalIntegral.integral_of_le (by norm_num),intervalIntegral.integral_of_le (by norm_num),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator measurableSet_Icc,Set.inter_self]
  have qprob : IsProfile (fun i => m⁻¹*p i) := by
    refine ⟨fun i => mul_nonneg (inv_nonneg.mpr mp.le) (hp i),?_⟩
    rw [← mul_sum,sum_m,inv_mul_cancel₀ mp.ne']
  have bound := value_le (show m⁻¹^2*((1/2)*M) ∈ feasible n from
    ⟨by positivity,_,qprob,scaled_window cap m⁻¹⟩)
  have v := mul_le_mul_of_nonneg_right bound (sq_nonneg m)
  have id : m⁻¹^2*((1/2)*M)*m^2 = M/2 := by field_simp
  rw [id] at v
  linarith

#print axioms value_le_half
end Green35Window
