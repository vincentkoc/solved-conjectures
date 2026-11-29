import Erdos840AutoconvolutionWidth
import FormalConjectures.ErdosProblems.«840»

/-! Transfer from the two pinned continuous constants to every Erdős 840 witness. -/
namespace Erdos840Green35
open Filter Finset Asymptotics
open scoped Topology Pointwise ENNReal

private theorem moments {A : ℕ→Finset ℕ} {c : ℝ}
    (size : (fun n => ((A n).card:ℝ)) ~[atTop] (fun n : ℕ => c*Real.sqrt n))
    (sums : (fun n => ((A n+A n).card:ℝ)) ~[atTop] (fun n => ((A n).card.choose 2:ℝ))) :
    Tendsto (fun n => ((A n).card:ℝ)^2/(n:ℝ)) atTop (𝓝 (c^2)) ∧
    Tendsto (fun n => ((((A n).card+1).choose 2-(A n+A n).card:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 0) := by
  let k (n : ℕ) := (A n).card
  have linear : Tendsto (fun n : ℕ => c*Real.sqrt n/Real.sqrt n) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    field_simp
  have scale : Tendsto (fun n => (k n:ℝ)/Real.sqrt n) atTop (𝓝 c) :=
    (size.div (IsEquivalent.refl (u:=fun n : ℕ => Real.sqrt n))).symm.tendsto_nhds linear
  have squares : Tendsto (fun n => (k n:ℝ)^2/(n:ℝ)) atTop (𝓝 (c^2)) := by
    simpa [div_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using scale.pow 2
  have sparse : Tendsto (fun n => (k n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply (scale.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).congr
    intro n
    change (k n:ℝ)/Real.sqrt n/Real.sqrt n=_
    rw [div_div,←sq,Real.sq_sqrt (Nat.cast_nonneg n)]
  have pairs : Tendsto (fun n => ((k n).choose 2:ℝ)/(n:ℝ)) atTop (𝓝 (c^2/2)) := by
    apply (show Tendsto _ _ (𝓝 (c^2/2)) by simpa using (squares.sub sparse).div_const 2).congr
    intro n
    rw [Nat.cast_choose_two]
    ring
  have sumScale := (sums.div (IsEquivalent.refl (u:=fun n : ℕ => (n:ℝ)))).symm.tendsto_nhds pairs
  have err := (pairs.add sparse).sub sumScale
  rw [add_zero,sub_self] at err
  refine ⟨squares,squeeze_zero (fun _ => by positivity) ?_ (by simpa using err.abs)⟩
  intro n
  by_cases h : (A n+A n).card≤((A n).card+1).choose 2
  · rw [Nat.cast_sub h,Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add]
    change ((k n:ℝ)+((k n).choose 2:ℝ)-_)/_≤|((k n).choose 2:ℝ)/_+(k n:ℝ)/_-_/ _|
    exact (by ring_nf;exact le_abs_self _)
  · rw [Nat.sub_eq_zero_of_le (by omega)]
    simp

/-- At normalized deficit `d`, each continuous constant bounds the
attainable squared size, along any unbounded orders. -/
theorem limit_deficit {ι : Type*} {l : Filter ι} [l.NeBot] (N : ι→ℕ) (A : ι→Finset ℕ)
    {c d : ℝ} (cp : 0<c) (sub : ∀ i,A i⊆Icc 1 (N i))
    (grow : Tendsto N l atTop)
    (square : Tendsto (fun i => ((A i).card:ℝ)^2/(N i:ℝ)) l (𝓝 (c^2)))
    (loss : Tendsto (fun i => ((((A i).card+1).choose 2-(A i+A i).card:ℕ):ℝ)/(N i:ℝ)) l (𝓝 d)) :
    (Green35.c ⊤).toReal*c^2≤2*(1+Real.sqrt d)^2 ∧ Constant1a.C1a*c^2≤4*(1+Real.sqrt d)^2 := by
  let D (i : ι) := ((A i).card+1).choose 2-(A i+A i).card
  let R (i : ι) := (Real.sqrt (N i)+Real.sqrt (D i))^2+1
  have lim : Tendsto (fun i => R i/(N i:ℝ)) l (𝓝 ((1+Real.sqrt d)^2)) := by
    have tail := (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).comp grow
    have v := (((tendsto_const_nhds (x:=(1:ℝ))).add (Real.continuous_sqrt.continuousAt.tendsto.comp loss)).pow 2).add tail
    rw [add_zero] at v
    apply v.congr'
    filter_upwards [grow.eventually_gt_atTop 0] with i hn
    have np : (0:ℝ)<N i := by exact_mod_cast hn
    have root := Real.sqrt_pos.mpr np
    change (1+Real.sqrt ((D i:ℝ)/(N i:ℝ)))^2+1/(N i:ℝ)=R i/(N i:ℝ)
    rw [Real.sqrt_div (Nat.cast_nonneg _),
      show 1+Real.sqrt (D i)/Real.sqrt (N i)=(Real.sqrt (N i)+Real.sqrt (D i))/Real.sqrt (N i) by field_simp,
      div_pow,Real.sq_sqrt np.le]
    dsimp only [R]
    ring
  have ev : ∀ᶠ i in l,
      ((Green35.c ⊤).toReal*(((A i).card:ℝ)^2/(N i:ℝ))≤2*(R i/(N i:ℝ))) ∧
      (Constant1a.C1a*(((A i).card:ℝ)^2/(N i:ℝ))≤4*(R i/(N i:ℝ))) := by
    filter_upwards [square.eventually_const_lt (sq_pos_of_pos cp)] with i sk
    have ne : (A i).Nonempty := by
      apply card_pos.mp
      by_contra! hk
      simp [Nat.eq_zero_of_le_zero hk] at sk
    obtain ⟨a,b⟩ := optimized (A i) (N i) ne (sub i)
    simpa only [←mul_div_assoc] using
      And.intro (div_le_div_of_nonneg_right a (Nat.cast_nonneg (N i) : (0:ℝ)≤N i))
        (div_le_div_of_nonneg_right b (Nat.cast_nonneg (N i) : (0:ℝ)≤N i))
  exact ⟨le_of_tendsto_of_tendsto (square.const_mul _) (lim.const_mul 2) (ev.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto (square.const_mul _) (lim.const_mul 4) (ev.mono fun _ h => h.2)⟩

/-- Each positive attained quasi-Sidon constant obeys both continuous
autoconvolution bounds, in the full unit interval and half-length conventions. -/
theorem constants_bound {c : ℝ} (hc : 0<c) (quasi : Erdos840.IsQuasiSidonConstant c) :
    (Green35.c ⊤).toReal*c^2≤2 ∧ Constant1a.C1a*c^2≤4 := by
  obtain ⟨A,sub,size,sums⟩ := quasi
  obtain ⟨sqsize,loss⟩ := moments size sums
  simpa only [Real.sqrt_zero,add_zero,one_pow,mul_one] using
    limit_deficit id A hc sub tendsto_id sqsize loss

/-- The 13/10 certificate in the half-length convention gives a bound on
the literal Erdős 840 constant, including the zero or negative cases. -/
theorem upper_of_thirteen_tenths (lower : 13/10≤Constant1a.C1a) {c : ℝ}
    (quasi : Erdos840.IsQuasiSidonConstant c) : c≤Real.sqrt (40/13) := by
  by_cases cp : 0<c
  · have h := (mul_le_mul_of_nonneg_right lower (sq_nonneg c)).trans (constants_bound cp quasi).2
    exact Real.le_sqrt_of_sq_le (by linarith)
  · exact (le_of_not_gt cp).trans (Real.sqrt_nonneg _)

/-- Numerical comparison in the unit-interval convention for a lower
certificate of 643/1000. -/
theorem upper_of_643 (lower : (0.643:ℝ≥0∞)≤Green35.c ⊤) {c : ℝ}
    (quasi : Erdos840.IsQuasiSidonConstant c) : c≤Real.sqrt (2000/643) := by
  by_cases cp : 0<c
  · have v := ENNReal.toReal_mono green_finite lower
    have lim : (643/1000:ℝ)≤(Green35.c ⊤).toReal := by
      change ((0.643:NNReal):ℝ)≤_ at v
      rw [NNReal.coe_ofScientific] at v
      exact (show (643/1000:ℝ)=0.643 by norm_num).symm ▸ v
    have h := (mul_le_mul_of_nonneg_right lim (sq_nonneg c)).trans (constants_bound cp quasi).1
    exact Real.le_sqrt_of_sq_le (by linarith)
  · exact (le_of_not_gt cp).trans (Real.sqrt_nonneg _)

/-- Compare the half-length certificate's consequence to the precise
upper constant in the pinned Pikhurko variant. -/
theorem compare_pikhurko :
    Real.sqrt (40/13) < (1/4+1/(Real.pi+2)^2)^(-(1:ℝ)/2) := by
  have pos : 0<(1/4+1/(Real.pi+2)^2 : ℝ) := by positivity
  rw [show -(1:ℝ)/2=-(1/2) by ring,Real.rpow_neg pos.le,←Real.sqrt_eq_rpow]
  have root : 0<Real.sqrt (1/4+1/(Real.pi+2)^2) := Real.sqrt_pos.mpr pos
  have lo : Real.sqrt (40/13)<9/5 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  apply lo.trans
  rw [lt_inv_comm₀ (by norm_num) root]
  apply (Real.sqrt_lt' (by norm_num)).mpr
  have frac : 1/(Real.pi+2)^2<1/25 := by
    apply one_div_lt_one_div_of_lt (by norm_num)
    nlinarith [Real.pi_gt_three,sq_nonneg (Real.pi-3)]
  linarith

#check (Erdos840.erdos_840.variants.pikhurko : ∀ c : ℝ,Erdos840.IsQuasiSidonConstant c →
  c≤(1/4+1/(Real.pi+2)^2)^(-(1:ℝ)/2))
#print axioms upper_of_643
#print axioms compare_pikhurko
#print axioms limit_deficit
#print axioms constants_bound
#print axioms upper_of_thirteen_tenths
end Erdos840Green35
