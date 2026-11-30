import Green51InteriorThinningMesh

/-! # A growing supply of labels gives the entire interval down to zero -/

open scoped Pointwise

open Finset Filter Topology Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51ThinnedSumsetInterval
open scoped Classical Pointwise

theorem lower_endpoint_step (r : ℕ) (nu : ℝ) :
    (1-exp (-((2:ℝ)^r*nu)))/(2:ℝ)^r-(1-exp (-((2:ℝ)^(r+1)*nu)))/(2:ℝ)^(r+1)=
      (1-exp (-((2:ℝ)^r*nu)))^2/(2*(2:ℝ)^r) := by
  have h := half_interval_width ((2:ℝ)^r*nu)
  rw [pow_succ,show (2:ℝ)^r*2*nu=2*((2:ℝ)^r*nu) by ring]
  field_simp at h ⊢
  linarith

theorem lower_endpoint_positive (r : ℕ) {nu : ℝ} (pn : 0<nu) :
    0<(1-exp (-((2:ℝ)^r*nu)))/(2:ℝ)^r ∧ (1-exp (-((2:ℝ)^r*nu)))/(2:ℝ)^r≤1/(2:ℝ)^r := by
  have small : exp (-((2:ℝ)^r*nu))<1 := exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  exact ⟨div_pos (by linarith) (by positivity),div_le_div_of_nonneg_right (by linarith only [exp_pos (-((2:ℝ)^r*nu))]) (by positivity)⟩

theorem dilute_cell {n r s t : ℕ} (rn : r≤n) (P : Finset (Cube n)) (sz : P.card=s) (cap : 2^r*t≤ s) :
    ∃ A⊆P,A.card=t ∧ (A+A).card≤2^(n-r) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' rn
  rw [Nat.add_sub_cancel]
  obtain ⟨c,large⟩ := heavy_cell P (cap.trans_eq sz.symm)
  obtain ⟨A,inc,at'⟩ := exists_subset_card_eq large
  obtain ⟨V,eq⟩ := lift_preimage (inc.trans inter_subset_right)
  refine ⟨A,inc.trans inter_subset_left,at',?_⟩
  rw [←eq,lifted_sums,cell_lift_card]
  exact (card_le_univ _).trans_eq (by simp [Cube,Fintype.card_pi])

theorem original (n s t : ℕ→ℕ) (gn : Tendsto n atTop atTop) (gt : Tendsto t atTop atTop)
    {nu : ℝ} (pos : 0<nu) (mass : Tendsto (fun i => (t i:ℝ)^2/(2*(2:ℝ)^(n i))) atTop (𝓝 nu))
    (room : ∀ᶠ i in atTop,s i≤2^(n i))
    (supply : Tendsto (fun i => (s i:ℝ)/t i) atTop atTop) {ε : ℝ} (ep : 0<ε) :
    Tendsto (fun i => ((spectrum_failures (n i) (s i) (t i) 0 (1-exp (-nu)) ε).card:ℝ)/
      ((2^(n i)).choose (s i):ℝ)) atTop (𝓝 0) := by
  obtain ⟨r,rr⟩ := exists_nat_gt (1/ε)
  have stepchoice : 1/(2:ℝ)^r<ε := by
    have rpow : (r:ℝ)≤(2:ℝ)^r := by exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n:=r)))
    have large : 1/ε<(2:ℝ)^r := rr.trans_le rpow
    apply (div_lt_iff₀ (by positivity)).mpr
    have h := (div_lt_iff₀ ep).mp large
    linarith
  have plenty : ∀ᶠ i in atTop,2^r*t i≤ s i := by
    filter_upwards [(tendsto_atTop.mp supply) ((2:ℝ)^r),(tendsto_atTop.mp gt) 1] with i h far
    exact_mod_cast (le_div_iff₀ (show (0:ℝ)<t i by exact_mod_cast (show 0<t i by omega))).mp h
  have sub : ∀ᶠ i in atTop,t i≤ s i := plenty.mono fun i h => (Nat.le_mul_of_pos_left _ (show 0<2^r by positivity)).trans h
  have tr := (sub.and room).mono (fun i p => p.1.trans p.2)
  have whole := Green51SlicePoissonHistogram.sumset_density n t gn gt tr pos.le mass ep
  have tcast := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp gt
  have tiny : Tendsto (fun i => (t i:ℝ)/(2:ℝ)^(n i)) atTop (𝓝 0) := by
    apply ((mass.const_mul 2).div_atTop tcast).congr'
    filter_upwards [(tendsto_atTop.mp gt) 1] with i sp
    have nz : (t i:ℝ)≠0 := by exact_mod_cast (show t i≠0 by omega)
    change 2*((t i:ℝ)^2/(2*(2:ℝ)^(n i)))/(t i:ℝ)=_
    field_simp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds whole
  · exact Eventually.of_forall fun i => by positivity
  · filter_upwards [plenty,sub,room,(tendsto_atTop.mp gn) r,tiny.eventually_lt_const ep] with i cap ts sn rn step
    have inc : spectrum_failures (n i) (s i) (t i) 0 (1-exp (-nu)) ε⊆absent_sample (n i) (s i) (t i) nu ε := by
      intro P hp
      obtain ⟨mem,z,zp,zu,all⟩ := mem_filter.mp hp
      by_contra ha
      have h : ¬∀ B⊆P,B.card=t i → ε≤|((B+B).card:ℝ)/(2:ℝ)^(n i)-(1-exp (-nu))| := fun q => ha (mem_filter.mpr ⟨mem,q⟩)
      push_neg at h
      obtain ⟨B,bp,bt,bd⟩ := h
      obtain ⟨A,ap,at',as'⟩ := dilute_cell rn P (mem_powersetCard.mp mem).2 cap
      have left : ((A+A).card:ℝ)/(2:ℝ)^(n i)<z+ε := by
        have c := div_le_div_of_nonneg_right (show ((A+A).card:ℝ)≤(2:ℝ)^(n i-r) by exact_mod_cast as') (show 0≤(2:ℝ)^(n i) by positivity)
        have eq : (2:ℝ)^(n i-r)/(2:ℝ)^(n i)=1/(2:ℝ)^r := by
          conv_lhs => rhs; rw [←Nat.sub_add_cancel rn,pow_add]
          field_simp
        rw [eq] at c;linarith
      have hi : z-ε<((B+B).card:ℝ)/(2:ℝ)^(n i) := by linarith only [zu,(abs_lt.mp bd).1]
      obtain ⟨C,cp,ct,ok⟩ := normalized_mesh ap bp at' bt ep left hi step
      exact (not_le.mpr ok) (all C cp ct)
    exact (div_le_div_of_nonneg_right (by exact_mod_cast card_le_card inc) (by positivity)).trans (absent_sample_bound ts sn nu ε)

end Green51ThinnedSumsetInterval

#print axioms Green51ThinnedSumsetInterval.lower_endpoint_step
#print axioms Green51ThinnedSumsetInterval.lower_endpoint_positive
#print axioms Green51ThinnedSumsetInterval.dilute_cell
#print axioms Green51ThinnedSumsetInterval.original
