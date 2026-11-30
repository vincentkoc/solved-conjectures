import Green3FiniteComponents

/-! # Maximizing the sharp finite-component bound over the upper endpoint -/

namespace Green3OptimalComponentMeasure

open Set MeasureTheory Green3FiniteComponents Green3FinitePrefixEnvelope Green3OpenProductIntervals

noncomputable def maximum (k : ℕ) : ℝ := sSup (profile k '' Icc 0 1)

theorem optimizer (k : ℕ) :
    ∃ d∈Icc (0:ℝ) 1, maximum k=profile k d ∧ ∀ x∈Icc (0:ℝ) 1, profile k x ≤ maximum k := by
  obtain ⟨d,hd,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (0:ℝ)≤1))
    (continuous_profile k).continuousOn
  have greatest : IsGreatest (profile k '' Icc 0 1) (profile k d) :=
    ⟨mem_image_of_mem _ hd,by rintro y ⟨x,hx,rfl⟩; exact hm hx⟩
  have eq : maximum k=profile k d := greatest.csSup_eq
  exact ⟨d,hd,eq,fun x hx => eq.symm ▸ hm hx⟩

def Admissible (k : ℕ) (A : Set ℝ) : Prop :=
  (∃ l h : Fin k → ℝ, A=⋃ i,Set.Ioo (l i) (h i)) ∧ A⊆Icc 0 1 ∧ ProductFree A

theorem sharp {k : ℕ} (hk : 0<k) : IsGreatest (volume '' {A : Set ℝ | Admissible k A})
    (ENNReal.ofReal (maximum k)) := by
  classical
  obtain ⟨d,hd,eq,bound⟩ := optimizer k
  have pos : 0 < maximum k := by
    refine lt_of_lt_of_le ?_ (bound (1/2) ⟨by norm_num,by norm_num⟩)
    unfold profile
    have lt : (1/2:ℝ)^(3*k)<1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
    positivity
  have dpos : 0<d := lt_of_le_of_ne hd.1 (by rintro rfl; simp [eq,profile] at pos)
  have dlt : d<1 := lt_of_le_of_ne hd.2 (by rintro rfl; simp [eq,profile] at pos)
  obtain ⟨l,h,A,uu,sub,_,_,fr,vol⟩ := attains hk dpos dlt
  constructor
  · exact ⟨A,⟨⟨l,h,uu⟩,sub,fr⟩,eq.symm ▸ vol⟩
  · rintro _ ⟨U,⟨⟨l,h,uu⟩,hs,hf⟩,rfl⟩
    rcases U.eq_empty_or_nonempty with rfl|ne
    · simp
    · have upper : BddAbove U := ⟨1,fun x hx => (hs hx).2⟩
      have lub := isLUB_csSup ne upper
      obtain ⟨x,hx⟩ := ne
      have p : sSup U∈Icc (0:ℝ) 1 := ⟨(hs hx).1.trans (lub.1 hx),lub.2 (fun y hy => (hs hy).2)⟩
      exact (fixed_top l h uu hs lub hf).trans (ENNReal.ofReal_le_ofReal (bound _ p))

theorem deficit {k : ℕ} {d : ℝ} (h : 0≤d) :
    1/3-profile k d=(1-d)^2/(3*(1+d+d^2))+d*d^(3*k)/(1+d+d^2) := by
  unfold profile
  field_simp
  ring

theorem lower {k : ℕ} {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    min ((1-t)^2/9) (t*t^(3*k)/3) ≤ 1/3-maximum k := by
  obtain ⟨d,hd,eq,_⟩ := optimizer k
  rw [eq,deficit hd.1]
  have den : 0<1+d+d^2 := by nlinarith [hd.1,sq_nonneg d]
  have cap : 1+d+d^2≤3 := by nlinarith [hd.2,mul_nonneg hd.1 (sub_nonneg.mpr hd.2)]
  have base : 0≤(1-d)^2/(3*(1+d+d^2)) := by positivity
  have tail : 0≤d*d^(3*k)/(1+d+d^2) := by have := hd.1; positivity
  rcases le_total d t with le|le
  · apply (min_le_left ..).trans
    have f : (1-t)^2/9≤(1-d)^2/9 := by gcongr; exact sub_nonneg.mpr ht.2
    apply f.trans
    exact (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)).trans (le_add_of_nonneg_right tail)
  · apply (min_le_right ..).trans
    have f : t*t^(3*k)/3≤d*d^(3*k)/3 := by have := ht.1; have := hd.1; gcongr
    exact f.trans ((div_le_div_of_nonneg_left (by have := hd.1; positivity) den cap).trans
      (le_add_of_nonneg_left base))

end Green3OptimalComponentMeasure

#print axioms Green3OptimalComponentMeasure.sharp
#print axioms Green3OptimalComponentMeasure.lower
