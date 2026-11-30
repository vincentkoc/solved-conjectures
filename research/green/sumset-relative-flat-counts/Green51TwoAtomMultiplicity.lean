import Green51PhysicalLogMarks
import Green51ConditionalRelativeFlats

/-! # The two-atom distribution of the unscaled logarithmic residual -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Classical Topology

theorem separated_cut {u v t : ℝ} (h : |u-v| < |v-t|) : t< u ↔ t< v := by
  by_cases b : t< v
  · rw [abs_of_pos (sub_pos.mpr b)] at h
    exact iff_of_true (by linarith [(abs_lt.mp h).1]) b
  · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt b))] at h
    exact iff_of_false (by linarith [(abs_lt.mp h).2]) b

noncomputable def atomTail (q l t : ℝ) :=
  (if t< l then (1:ℝ) else 0)*q+(if t<0 then (1:ℝ) else 0)*(1-q)

theorem two_values {V : Type*} (p : ℝ) (T : Finset V) (P : Finset V → Prop) (l t : ℝ) :
    prob p T (fun A => t<(if P A then l else 0))=atomTail (prob p T P) l t := by
  let a : ℝ := if t< l then 1 else 0
  let b : ℝ := if t<0 then 1 else 0
  let f := fun A : Finset V => if P A then (1:ℝ) else 0
  let g := fun A : Finset V => if ¬P A then (1:ℝ) else 0
  have pos : expect p T f=prob p T P := by
    apply expect_congr_on
    intro A _
    by_cases h : P A <;> simp [f,h]
  have neg : expect p T g=prob p T (fun A => ¬P A) := by
    apply expect_congr_on
    intro A _
    by_cases h : P A <;> simp [g,h]
  calc
    _ = expect p T (fun A => a*f A+b*g A) := by
      apply expect_congr_on
      intro A _
      by_cases h : P A <;> simp [a,b,f,g,h]
    _ = a*prob p T P+b*prob p T (fun A => ¬P A) := by rw [expect_mix,pos,neg]
    _ = _ := by rw [prob_not];rfl

noncomputable def residual (n r : ℕ) (A : Finset (Cube (n+2))) :=
  log (1+(contained r A:ℝ))-log (max 1 (graphMean (n+2-r) r (vacancies A)))

theorem residual_tail {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x t : ℝ}
    (nz : t≠0) (away : t≠log (limitingScale r))
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n r A)) atTop
      (𝓝 (atomTail (normalCDF (-x)) (log (limitingScale r)) t)) := by
  let l := log (limitingScale r)
  let δ := min |l-t| |(0:ℝ)-t|
  have dp : 0<δ := lt_min (abs_pos.mpr (sub_ne_zero.mpr away.symm)) (abs_pos.mpr (sub_ne_zero.mpr nz.symm))
  have error := fixed_mark hr p dp center
  have occ := gaussian_readout hr p center
  have occ' : Tendsto (fun n => present n r (p n)) atTop (𝓝 (normalCDF (-x))) := by
    apply occ.congr'
    filter_upwards [eventually_ge_atTop r] with n h
    exact (present_eq (by omega : r< n+2) (p n)).symm
  have ref : Tendsto (fun n => atomTail (present n r (p n)) l t) atTop (𝓝 (atomTail (normalCDF (-x)) l t)) :=
    (occ'.const_mul _).add (((tendsto_const_nhds (x:=(1:ℝ))).sub occ').const_mul _)
  let W := fun n => prob (p n) (univ : Finset (Cube (n+2))) (fun A => t< residual n r A)
  let V := fun n => atomTail (present n r (p n)) l t
  have bound (n : ℕ) : |W n-V n|≤ markFailure n r (p n) (limitingScale r) δ := by
    let M := fun A : Finset (Cube (n+2)) => if 0< contained r A then l else 0
    let P := fun A => t< residual n r A
    let Q := fun A => t< M A
    let E := fun A => δ≤|residual n r A-M A|
    have same (A) (no : ¬E A) : P A ↔ Q A := by
      have cap : δ≤|M A-t| := by
        by_cases pos : 0< contained r A
        · simpa only [M,if_pos pos] using (min_le_left |l-t| |(0:ℝ)-t|)
        · simpa only [M,if_neg pos] using (min_le_right |l-t| |(0:ℝ)-t|)
      exact separated_cut ((lt_of_not_ge no).trans_le cap)
    have bound (B C : Finset (Cube (n+2)) → Prop) (h : ∀ A,B A → C A ∨ E A) :
        prob (p n) univ B≤ prob (p n) univ C+prob (p n) univ E :=
      (prob_mono (p n).2.1 (p n).2.2 univ (fun A _ ha => h A ha)).trans (prob_union (p n).2.1 (p n).2.2 univ C E)
    have lbound := bound P Q (fun A h => by by_cases he : E A;exact Or.inr he;exact Or.inl ((same A he).mp h))
    have ubound := bound Q P (fun A h => by by_cases he : E A;exact Or.inr he;exact Or.inl ((same A he).mpr h))
    have eq : prob (p n) univ Q=V n := by
      have eq' := two_values (p n) (univ : Finset (Cube (n+2))) (fun A => 0<contained r A) l t
      apply Eq.trans _ eq'
      apply expect_congr_on
      intro A _
      by_cases pos : 0<contained r A <;> simp [Q,M,pos]
    change |prob (p n) univ P-V n|≤ prob (p n) univ E
    rw [eq] at lbound ubound
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have z : Tendsto (fun n => W n-V n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) bound error
  simpa only [zero_add,sub_add_cancel,V,W] using z.add ref

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.separated_cut
#print axioms Green51AffineCountConcentration.two_values
#print axioms Green51AffineCountConcentration.residual_tail
