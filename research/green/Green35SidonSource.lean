import Green35SidonJoint

/-! Identification of the pointwise mass constant in Cilleruelo–Ruzsa–Vinuesa, equation (1). -/
namespace Green35Sidon
open Finset Filter MeasureTheory Green35Window Green35Polynomial Erdos840Green35
open scoped Convolution ENNReal Topology

/-- Nonnegative unit-interval functions whose autoconvolution exists and is at most one
at every point, as in equation (1) of Cilleruelo–Ruzsa–Vinuesa. -/
def pointwiseMasses : Set ℝ := {m | ∃ f : ℝ → ℝ, Integrable f ∧ (∀ t, 0≤f t) ∧
  Function.support f ⊆ Set.Icc 0 1 ∧ (∀ x, Integrable (fun t => f t*f (x-t)) ∧ (f ⋆ f) x ≤ 1) ∧
  m = ∫ t, f t}

noncomputable def sigma : ℝ := sSup pointwiseMasses

private theorem scaled_conv (f : ℝ → ℝ) (r x : ℝ) :
    ((fun t => r*f t) ⋆ (fun t => r*f t)) x = r^2*(f ⋆ f) x := by
  change (∫ t, (r*f t)*(r*f (x-t))) = r^2*∫ t, f t*f (x-t)
  rw [←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun t => by ring)

private theorem mass_bound {m : ℝ} (hm : m∈pointwiseMasses) : m ≤ Real.sqrt B := by
  obtain ⟨g,ig,positive,supp,cap,rfl⟩ := hm
  let m := ∫ t, g t
  by_cases p : 0 < m
  · let f (t : ℝ) := m⁻¹*g t
    have dens : Green35.IsUnitIntervalDensity f := by
      refine ⟨ig.const_mul _,fun t => mul_nonneg (inv_nonneg.mpr p.le) (positive t),?_,?_⟩
      · intro t ht;apply supp;intro z;apply ht;change m⁻¹*g t=0;rw [z,mul_zero]
      · change (∫ t, m⁻¹*g t)=1
        rw [integral_const_mul];exact inv_mul_cancel₀ p.ne'
    have bound : Green35.c ⊤ ≤ ENNReal.ofReal (m⁻¹^2) := by
      apply (sInf_le ⟨f,dens,rfl⟩ : Green35.c ⊤ ≤ _).trans
      rw [eLpNorm_exponent_top]
      apply eLpNormEssSup_le_of_ae_bound
      apply Eventually.of_forall;intro t
      have nonneg : 0≤(g ⋆ g) t := integral_nonneg fun x => mul_nonneg (positive x) (positive _)
      rw [Real.norm_eq_abs,show (f ⋆ f) t = _ from scaled_conv g m⁻¹ t,
        abs_of_nonneg (mul_nonneg (sq_nonneg _) nonneg)]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (cap t).2 (sq_nonneg m⁻¹)
    have realBound := ENNReal.toReal_mono ENNReal.ofReal_ne_top bound
    rw [ENNReal.toReal_ofReal (sq_nonneg _),inv_pow] at realBound
    have eq : m^2 ≤ B := by
      change m^2 ≤ (Green35.c ⊤).toReal⁻¹
      simpa only [inv_inv] using inv_anti₀ green_positive realBound
    exact (Real.le_sqrt (by positivity) (by exact inv_nonneg.mpr green_positive.le)).mpr eq
  · exact (le_of_not_gt p).trans (Real.sqrt_nonneg _)

private theorem realize {n h : ℕ} (hn : 0<n) (hh : 0<h) {p : Fin n → ℝ}
    (hp : IsProfile p) {M a : ℝ} (hm : WindowCap p M) (ha : 0≤a) (small : a^2*(loss n h*M)≤1) :
    a∈pointwiseMasses := by
  let L := (n:ℝ)-1+h
  let w := (h:ℝ)/L
  let loc (i : Fin n) := (i.val:ℝ)/L
  let f := boxes p loc w
  let r := a/w
  have n1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hr : (0:ℝ)<h := by exact_mod_cast hh
  have hL : 0<L := by dsimp [L];linarith
  have hw : 0<w := div_pos hr hL
  have m2 : MemLp (fun t => r*f t) 2 := (boxes_memLp p loc w).const_mul r
  refine ⟨fun t => r*f t,(boxes_integrable p loc w).const_mul _,
    fun t => mul_nonneg (div_nonneg ha hw.le) (boxes_nonneg hp.1 loc w t),?_,?_,?_⟩
  · intro t ht
    by_contra out
    apply ht
    change r*f t=0
    apply mul_eq_zero_of_right;unfold f boxes
    apply sum_eq_zero;intro i _
    rw [box_value,if_neg,mul_zero]
    rintro ⟨low,high⟩
    apply out
    have imax : (i.val:ℝ)+1≤n := by exact_mod_cast i.isLt
    refine ⟨(by dsimp [loc];positivity : 0≤loc i).trans low,high.le.trans ?_⟩
    dsimp only [loc,w]
    rw [←add_div,div_le_one hL]
    dsimp [L];linarith
  · intro x
    refine ⟨m2.integrable_mul (m2.comp_measurePreserving (Measure.measurePreserving_sub_left volume x)),?_⟩
    rw [scaled_conv]
    have bound := window_convolution p hp hm hn h hL x
    apply (mul_le_mul_of_nonneg_left bound (sq_nonneg r)).trans
    calc r^2*(w*((h+1:ℝ)*M/n)) = a^2*(loss n h*M) := by
           dsimp [r,w,L,loss];field_simp
         _ ≤ _ := small
  · rw [integral_const_mul,show (∫ t, f t)=w from by
      dsimp only [f];rw [integral_boxes p loc w hw.le,hp.2,one_mul]]
    exact (div_mul_cancel₀ a hw.ne').symm

/-- The original pointwise normalization equals the square root of the reciprocal
of the essential Green constant. -/
theorem sigma_eq : sigma = Real.sqrt B := by
  have zero : 0∈pointwiseMasses := by
    refine ⟨0,integrable_zero ..,by simp,by simp,?_,by simp⟩
    intro x;simp [convolution_def]
  have bp : 0<B := inv_pos.mpr green_positive
  apply le_antisymm (csSup_le ⟨0,zero⟩ (fun _ => mass_bound))
  apply le_of_forall_lt
  intro a₀ h₀
  obtain ⟨a,lo,ha⟩ := exists_between h₀
  apply lo.trans_le
  by_cases hp : 0<a
  · have sq : a^2<B := (Real.lt_sqrt hp.le).mp ha
    let c := (Green35.c ⊤).toReal
    have cp : 0<c := green_positive
    have gap : a^2*c<1 := by
      change a^2<c⁻¹ at sq
      rwa [←one_div,lt_div_iff₀ cp] at sq
    have inv : Tendsto (fun n : ℕ => (Real.sqrt (n:ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have ef : Tendsto errorFactor atTop (𝓝 1) := by
      change Tendsto (fun n : ℕ => (1+(Real.sqrt (n:ℝ))⁻¹)^2) atTop (𝓝 1)
      simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add inv).pow 2
    have cv : Tendsto (fun n => a^2*(errorFactor n*c)) atTop (𝓝 (a^2*c)) := by
      simpa using (ef.mul_const c).const_mul (a^2)
    obtain ⟨n,good,hn⟩ := (((tendsto_order.mp cv).2 1 gap).and (eventually_gt_atTop 0)).exists
    obtain ⟨h,hh,le⟩ := exists_width hn
    have lp := loss_pos hn hh
    have vl := (bracket hn).1.1
    have near : value n < (1/a^2)/loss n h := by
      rw [lt_div_iff₀ lp,lt_div_iff₀ (sq_pos_of_pos hp)]
      calc value n*loss n h*a^2 ≤ c*errorFactor n*a^2 :=
             mul_le_mul_of_nonneg_right (mul_le_mul vl le lp.le cp.le) (sq_nonneg a)
           _ < 1 := by linarith only [good]
    obtain ⟨M,⟨_,p,profile,cap⟩,mclose⟩ := exists_lt_of_csInf_lt (feasible_nonempty hn) near
    have msmall := (lt_div_iff₀ (sq_pos_of_pos hp)).mp ((lt_div_iff₀ lp).mp mclose)
    exact le_csSup ⟨_,fun _ => mass_bound⟩ (realize hn hh profile cap hp.le (by linarith only [msmall]))
  · exact (le_of_not_gt hp).trans (le_csSup ⟨_,fun _ => mass_bound⟩ zero)

/-- With the original pointwise supremum in the published fixed-cap input, the
ordered normalized sizes tend to that same supremum along every sparse path. -/
theorem crv_joint_limit
    (known : Tendsto (fun g : ℕ => liminf (fun n : ℕ =>
      (extremal g n:ℝ)/Real.sqrt ((g:ℝ)*n)) atTop) atTop (𝓝 sigma))
    {g n : ℕ → ℕ} (hg : Tendsto g atTop atTop) (hn : Tendsto (fun j => n j/g j) atTop atTop) :
    Tendsto (fun j => (extremal (g j) (n j):ℝ)/Real.sqrt ((g j:ℝ)*n j)) atTop (𝓝 sigma) := by
  rw [sigma_eq] at known ⊢
  exact sparse_card_limit (fixedLower_of_iterated known) hg hn

#print axioms pointwiseMasses
#print axioms sigma
#print axioms sigma_eq
#print axioms crv_joint_limit
end Green35Sidon
