import MahlerComplementarySignature

/-! The Schinzel–Garza bound, stated for the original integer-polynomial Mahler measure. -/
noncomputable section
open Real Finset Polynomial
namespace LehmerMahlerMeasureProblem.RealRootBounds

def realIndices (f : ℤ[X]) : Finset (Fin (rootList f).length) :=
  univ.filter (fun i => (rootAt f i).im=0)

def realCount (f : ℤ[X]) : ℕ := (realIndices f).card

theorem degree_card (f : ℤ[X]) : (rootList f).length=f.natDegree := by
  rw [rootList,Multiset.length_toList,(IsAlgClosed.splits (complexification f)).natDegree_eq_card_roots.symm]
  exact Polynomial.natDegree_map_eq_of_injective (Int.cast_injective (α:=ℂ)) _

private theorem solve_quadratic {u T : ℝ} (t : 0<T) (h : 1+T*u ≤ T^2) :
    (u+√(u^2+4))/2 ≤ T := by
  have sub : u < T := by
    by_contra! bad
    nlinarith only [h,mul_le_mul_of_nonneg_left bad t.le]
  have root : √(u^2+4) ≤ 2*T-u := Real.sqrt_le_iff.mpr
    ⟨by linarith,by nlinarith only [h]⟩
  linarith

/-- Garza's signature-dependent lower bound. Real roots are counted with multiplicity. -/
theorem garza (f : ℤ[X]) (h0 : f.eval 0≠0) (hp : f.eval 1≠0) (hm : f.eval (-1)≠0)
    (hr : 0 < realCount f) :
    let r : ℝ := realCount f
    let d : ℝ := f.natDegree
    let u : ℝ := (2:ℝ)^(1-d/r)
    ((u+√(u^2+4))/2)^(r/2) ≤ mahlerMeasureZ f := by
  classical
  let M := mahlerMeasureZ f
  let s := realIndices f
  let r : ℝ := s.card
  let w := r⁻¹
  let T := (M^2)^w
  let B := ((2:ℝ)^sᶜ.card)^w
  let u : ℝ := 2^(1-(f.natDegree:ℝ)/r)
  have rpos : 0<r := Nat.cast_pos.mpr hr
  have H := integer_products f h0 hp hm
  have Mpos : 0<M := by
    have ne : M≠0 := by
      intro e
      have hzero := H.1
      change 1 ≤ M^2*_ at hzero
      rw [e] at hzero
      norm_num at hzero
    have posP : 0 < ∏ i, envelope (rootAt f i) := Finset.prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (envelope_one _)
    exact lt_of_le_of_ne (show 0 ≤ M by rw [show M= _ from measure_product f]; positivity) ne.symm
  have physical (i) (hi : i∈s) : ∃ x : ℝ,rootAt f i=(x:ℂ) := by
    refine ⟨(rootAt f i).re,Complex.ext rfl ?_⟩
    exact (Finset.mem_filter.mp hi).2
  have h := signature_quadratic (rootAt f) s (Finset.card_pos.mp hr) physical M Mpos H.1 H.2
  have total : (sᶜ.card:ℝ)+r=f.natDegree := by
    have card := Finset.card_add_card_compl s
    simp only [Fintype.card_fin,degree_card] at card
    dsimp only [r]
    exact_mod_cast (show sᶜ.card+s.card=f.natDegree by omega)
  have coeff : u=B⁻¹ := by
    dsimp only [u,B,w]
    rw [←Real.rpow_natCast_mul (by norm_num : 0≤(2:ℝ)),←Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    congr 1
    field_simp
    linarith only [total]
  have tpos : 0<T := Real.rpow_pos_of_pos (sq_pos_of_pos Mpos) _
  have bnd : 1+T*u ≤ T^2 := by rw [coeff,←div_eq_mul_inv];exact h
  have root := solve_quadratic tpos bnd
  have elevate := Real.rpow_le_rpow (by positivity) root (show 0≤r/2 by positivity)
  change ((u+√(u^2+4))/2)^(r/2) ≤ M
  apply elevate.trans_eq
  dsimp only [T,w]
  rw [←Real.rpow_natCast_mul Mpos.le,←Real.rpow_mul Mpos.le]
  norm_num
  rw [show (2:ℝ)*r⁻¹*(r/2)=1 by field_simp,rpow_one]

#print axioms LehmerMahlerMeasureProblem.RealRootBounds.degree_card
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.garza
end LehmerMahlerMeasureProblem.RealRootBounds
end

/-! Consequences of Garza's bound for the real roots of a possible Lehmer sequence. -/
noncomputable section
open Real Finset Polynomial Filter
namespace LehmerMahlerMeasureProblem.RealRootBounds

theorem count_le_degree (f : ℤ[X]) : realCount f ≤ f.natDegree := by
  have h := (realIndices f).card_le_univ
  rw [Fintype.card_fin] at h
  exact h.trans_eq (degree_card f)

/-- Schinzel's bound for a totally real polynomial with no roots at zero or either unit. -/
theorem totally_real (f : ℤ[X]) (h0 : f.eval 0≠0) (hp : f.eval 1≠0) (hm : f.eval (-1)≠0)
    (rd : realCount f = f.natDegree) (hd : 0 < f.natDegree) :
    ((1+√5)/2 : ℝ)^((f.natDegree:ℝ)/2) ≤ mahlerMeasureZ f := by
  have h := garza f h0 hp hm (rd.symm ▸ hd)
  dsimp only at h
  rw [rd,div_self (Nat.cast_pos.mpr hd).ne'] at h
  norm_num at h ⊢
  exact h

/-- A small Mahler measure forces the weighted count of real roots to be small. -/
theorem signature_obstruction (f : ℤ[X]) (h0 : f.eval 0≠0) (hp : f.eval 1≠0)
    (hm : f.eval (-1)≠0) (hr : 0<realCount f) :
    let r : ℝ := realCount f
    r * (2:ℝ)^(-(f.natDegree:ℝ)/r) ≤ 3*Real.log (mahlerMeasureZ f) := by
  let r : ℝ := realCount f
  let d : ℝ := f.natDegree
  let x : ℝ := 2^(-d/r)
  have rp : 0<r := Nat.cast_pos.mpr hr
  have rd : r ≤ d := Nat.cast_le.mpr (count_le_degree f)
  have xp : 0<x := Real.rpow_pos_of_pos (by norm_num) _
  have xh : x ≤ 1/2 := by
    calc x ≤ (2:ℝ)^(-1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
                               ((div_le_iff₀ rp).mpr (by linarith))
         _ = _ := by norm_num
  have co : (2:ℝ)^(1-d/r) = 2*x := by
    dsimp only [x]
    rw [show 1-d/r=1+(-d/r) by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  have g := garza f h0 hp hm hr
  change (((2:ℝ)^(1-d/r)+√(((2:ℝ)^(1-d/r))^2+4))/2)^(r/2) ≤ _ at g
  rw [co] at g
  have sqlo : (2:ℝ) ≤ √((2*x)^2+4) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith only [sq_nonneg (2*x)]
  have bnd : (1+x)^(r/2) ≤ mahlerMeasureZ f :=
    (Real.rpow_le_rpow (by positivity) (by linarith only [sqlo]) (by positivity)).trans g
  have lg := Real.log_le_log (Real.rpow_pos_of_pos (by positivity) _) bnd
  rw [Real.log_rpow (by positivity)] at lg
  have lgn : 0 ≤ Real.log (1+x) := Real.log_nonneg (by linarith)
  have inv := Real.log_le_sub_one_of_pos (inv_pos.mpr (show 0<1+x by positivity))
  rw [Real.log_inv] at inv
  have low := mul_le_mul_of_nonneg_right inv (show 0≤1+x by positivity)
  rw [sub_mul,inv_mul_cancel₀ (by positivity : (1+x:ℝ)≠0),one_mul] at low
  have cost : x ≤ (3/2)*Real.log (1+x) := by
    nlinarith only [low,mul_le_mul_of_nonneg_left xh lgn]
  change r*x ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left cost rp.le,lg]

/-- Necessary condition on every sequence approaching measure one and avoiding the three specified roots. -/
theorem signature_obstruction_tendsto (f : ℕ → ℤ[X])
    (h0 : ∀ n, (f n).eval 0≠0) (hp : ∀ n, (f n).eval 1≠0) (hm : ∀ n,(f n).eval (-1)≠0)
    (hM : Tendsto (fun n => mahlerMeasureZ (f n)) atTop (nhds 1)) :
    Tendsto (fun n => (realCount (f n):ℝ) * (2:ℝ)^(-((f n).natDegree:ℝ)/(realCount (f n):ℝ)))
      atTop (nhds 0) := by
  have bound (n : ℕ) : (realCount (f n):ℝ)*(2:ℝ)^(-((f n).natDegree:ℝ)/(realCount (f n):ℝ))
      ≤ |3*Real.log (mahlerMeasureZ (f n))| := by
    by_cases hr : 0<realCount (f n)
    · exact (signature_obstruction (f n) (h0 n) (hp n) (hm n) hr).trans (le_abs_self _)
    · simp [Nat.eq_zero_of_not_pos hr]
  apply squeeze_zero (fun n => mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)) bound
  simpa using ((Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp hM |>.const_mul 3).abs

/-- A Lehmer sequence avoiding the three specified roots has asymptotically zero real-root fraction. -/
theorem real_fraction_tendsto (f : ℕ → ℤ[X])
    (h0 : ∀ n, (f n).eval 0≠0) (hp : ∀ n, (f n).eval 1≠0) (hm : ∀ n,(f n).eval (-1)≠0)
    (hM : Tendsto (fun n => mahlerMeasureZ (f n)) atTop (nhds 1)) :
    Tendsto (fun n => (realCount (f n):ℝ)/((f n).natDegree:ℝ)) atTop (nhds 0) := by
  have h := signature_obstruction_tendsto f h0 hp hm hM
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall (fun n => ha.trans_le (by positivity)),?_⟩
  intro ε he
  filter_upwards [h.eventually_lt_const (Real.rpow_pos_of_pos (by norm_num : (0:ℝ)<2) (-(1/ε)))] with n hn
  by_contra! contra
  have hr : 0<realCount (f n) := by
    by_contra! zz
    simp [Nat.eq_zero_of_le_zero zz,he.not_ge] at contra
  have rp : 0<(realCount (f n):ℝ) := Nat.cast_pos.mpr hr
  have dp : 0<((f n).natDegree:ℝ) := Nat.cast_pos.mpr (hr.trans_le (count_le_degree _))
  have prod := (le_div_iff₀ dp).mp contra
  have expLe : -(1/ε) ≤ -((f n).natDegree:ℝ)/(realCount (f n):ℝ) := by
    rw [neg_div,neg_le_neg_iff,div_le_div_iff₀ rp he]
    linarith only [prod]
  have lePow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) expLe
  have R : (1:ℝ)≤(realCount (f n):ℝ) := by exact_mod_cast hr
  exact (not_lt_of_ge (lePow.trans (le_mul_of_one_le_left (Real.rpow_nonneg (by norm_num) _) R))) hn


#check (@LehmerMahlerMeasureProblem.lehmer_mahler_measure_problem :
  1 < LehmerMahlerMeasureProblem.lehmerConstant)
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.count_le_degree
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.totally_real
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.signature_obstruction
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.signature_obstruction_tendsto
#print axioms LehmerMahlerMeasureProblem.RealRootBounds.real_fraction_tendsto
end LehmerMahlerMeasureProblem.RealRootBounds
end
