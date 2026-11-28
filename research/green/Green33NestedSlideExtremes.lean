import Green33CriticalProgressionLifts
import Green33GrowingSlideVariance
import Green33GrowingQuotientSlides

/-! Both endpoint laws occur on the same critical witnesses at nested growing quotient orders. -/
open Filter Finset Green33LayerSlides Green33StrictReduction Green33SlideConcentration
open scoped Pointwise Topology
namespace Green33SlideFloor

private theorem full_of_robust {m p:ℕ+} (T:Finset (ZMod (m*p)))
    (h:∀ shifts,StrictCover (displaced (Green33RobustLifts.projection m p) T shifts)) : T+T=univ := by
  have strict:=h (fun _=>0)
  have eq:displaced (Green33RobustLifts.projection m p) T (fun _=>0)=T:=by simp [displaced]
  rw [eq] at strict
  apply eq_univ_of_forall
  intro x
  obtain ⟨a,ha,b,hb,_,rfl⟩:=strict x
  exact add_mem_add ha hb

private theorem select_nested (green:OrdinaryLimit) (r R:ℕ) (ε:ℝ) (ep:0<ε) :
    ∃ m p:ℕ+,∃ div:2*r+1∣m.val, R ≤ m.val ∧ R≤p.val ∧ ∃ T:Finset (ZMod (m*p)),
      (∀ h,StrictCover (displaced (Green33RobustLifts.projection m p) T h)) ∧
      |(T.card:ℝ)/Real.sqrt ((m*p).val)-Real.sqrt 2|<ε ∧
      slideTail (cyclicProjection (m:=⟨2*r+1,by omega⟩) (n:=m*p) (div.trans (dvd_mul_right _ _)))
        T (oddCoverage r) ε<ε := by
  let D:ℕ+:=⟨2*r+1,by omega⟩
  obtain ⟨m,A,l,grow,div,large,robust,size⟩:=
    Green33RobustLifts.green_iff_robust_progressions.mp green D id
  let p (i:ℕ):=Green33RobustLifts.squareOrder (Green33RobustLifts.width (A i).card (l i))
  let n (i:ℕ):=m i*p i
  let T (i:ℕ):Finset (ZMod (n i)):=Green33RobustLifts.basis (A i) (l i)
  have ambient (i:ℕ):(m i).val≤(n i).val:=Nat.le_mul_of_pos_right _ (p i).pos
  have kernel (i:ℕ):(m i).val≤(p i).val:=by
    have h:= (large i).2
    change (m i).val<(Green33RobustLifts.width (A i).card (l i)).val at h
    change _≤(Green33RobustLifts.width (A i).card (l i)).val^2
    nlinarith
  have divides (i:ℕ):D.val∣(n i).val:=(div i).trans (dvd_mul_right _ _)
  have full (i:ℕ):T i+T i=univ:=full_of_robust (m:=m i) (p:=p i) (T i) (robust i)
  have law:=fixed_quotient_concentration (show Odd D.val from ⟨r,rfl⟩) n T
    (fun i=>cyclicProjection (divides i)) (fun i=>ZMod.castHom_surjective (divides i))
    (tendsto_atTop_mono ambient grow) full size ε ep
  rw [show (D.val-1)/2=r by dsimp [D];omega] at law
  obtain ⟨i,⟨big,near⟩,ok⟩:=(((grow.eventually (eventually_ge_atTop R)).and
    (Metric.tendsto_nhds.mp size ε ep)).and (law.eventually_lt_const ep)).exists
  exact ⟨m i,p i,div i,big,big.trans (kernel i),T i,robust i,near,ok⟩

/-- Along the same witnesses, almost all coarse slides cover the limiting
fraction 1−1/e, while every fine slide gives strict full coverage. -/
theorem green_iff_nested_slide_extremes : OrdinaryLimit ↔
    ∃ m p:ℕ→ℕ+,∃ div:∀ r,2*r+1∣(m r).val, ∃ T:∀ r,Finset (ZMod (m r*p r)),
      Tendsto (fun r=>(m r).val) atTop atTop ∧ Tendsto (fun r=>(p r).val) atTop atTop ∧
      (∀ r h,StrictCover (displaced (Green33RobustLifts.projection (m r) (p r)) (T r) h)) ∧
      Tendsto (fun r=>((T r).card:ℝ)/Real.sqrt ((m r*p r).val)) atTop (𝓝 (Real.sqrt 2)) ∧
      ∀ ε:ℝ,0<ε → Tendsto (fun r=>slideTail (cyclicProjection (m:=⟨2*r+1,by omega⟩) (n:=m r*p r)
        ((div r).trans (dvd_mul_right _ _))) (T r) (1-Real.exp (-1)) ε) atTop (𝓝 0) := by
  constructor
  · intro green
    let δ (r:ℕ):ℝ:=1/((r:ℝ)+1)
    choose m p div big large T robust size prob using fun r=>select_nested green r r (δ r) (by unfold δ;positivity)
    refine ⟨m,p,div,T,tendsto_atTop_mono big tendsto_id,tendsto_atTop_mono large tendsto_id,robust,?_,?_⟩
    · apply tendsto_iff_dist_tendsto_zero.mpr
      simpa only [Real.dist_eq] using squeeze_zero (fun _=>abs_nonneg _) (fun r=>(size r).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    · intro ε ep
      let x:=1-Real.exp (-1)
      have close:Tendsto (fun r=>|oddCoverage r-x|) atTop (𝓝 0):=by
        simpa only [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp oddCoverage_limit
      have tiny:Tendsto δ atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
      have gap:∀ᶠ r in atTop,δ r+|oddCoverage r-x|<ε:=(tiny.add close).eventually_lt_const (by simpa using ep)
      apply squeeze_zero' (Eventually.of_forall fun _=>by unfold slideTail;positivity) _ tiny
      filter_upwards [gap] with r hr
      apply le_trans _ (prob r).le
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro h bad
      refine mem_filter.mpr ⟨(mem_filter.mp bad).1,?_⟩
      let y:=coverage (cyclicProjection (m:=⟨2*r+1,by omega⟩) (n:=m r*p r) ((div r).trans (dvd_mul_right _ _))) (T r) h
      have hb:ε≤|y-x|:=(mem_filter.mp bad).2
      change δ r≤|y-oddCoverage r|
      linarith [abs_sub_le y (oddCoverage r) x]
  · rintro ⟨m,p,_,T,grow,_,robust,size,_⟩ ε ep
    apply frequently_atTop.mpr
    intro R
    obtain ⟨r,big,near⟩:=((grow.eventually (eventually_ge_atTop R.val)).and (Metric.tendsto_nhds.mp size ε ep)).exists
    have full:=full_of_robust (m:=m r) (p:=p r) (T r) (robust r)
    exact ⟨m r*p r,big.trans (Nat.le_mul_of_pos_right _ (p r).pos),T r,full,by rw [Real.dist_eq] at near;convert near using 1;norm_cast⟩
#print axioms green_iff_nested_slide_extremes
end Green33SlideFloor
