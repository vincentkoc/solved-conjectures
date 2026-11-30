import Green51SubsetExponentialBound
import Green51UniformSliceConcentration

/-! # Exponential exceptional fractions for all representation thresholds -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum
namespace Green51UniformSliceConcentration
open scoped Classical Pointwise

theorem exponential_single {n s : ℕ} (room : s≤Fintype.card (Cube n)) (h : ℕ) {t τ : ℝ}
    (tpos : 0≤t) (small : t*(s:ℝ)≤1) :
    ((single_failures n s h τ).card:ℝ)/(slice n s).card≤
      2*exp (s*(t*s)^2-t*τ) := by
  classical
  let S := slice n s
  let f (A : Finset (Cube n)) := (punctured_layer A h:ℝ)-layer_mean n s h
  let B := single_failures n s h τ
  have bnd : swap_bound (univ : Finset (Cube n)) s (fun A => (punctured_layer A h:ℝ)) (s:ℝ) := by
    intro T sub sz x hx y hy
    exact (swap_popular _ s h T sub sz x hx y hy).trans (by exact_mod_cast Nat.sub_le s 1)
  have mg (u : ℝ) (ok : |u| * s≤1) :
      (∑ A∈S,exp (u*f A))/S.card≤exp (s*(u*s)^2) :=
    centered_exponential (univ : Finset (Cube n)) s _ (by positivity) ok (by simpa only [card_univ] using room) bnd
  have up := mg t (by simpa [abs_of_nonneg tpos] using small)
  have down := mg (-t) (by simpa [abs_of_nonneg tpos] using small)
  have pt (A : Finset (Cube n)) (bad : A∈B) : exp (t*τ)≤exp (t*f A)+exp (-t*f A) := by
    have b : τ≤|f A| := (mem_filter.mp bad).2
    by_cases sign : 0≤f A
    · rw [abs_of_nonneg sign] at b
      exact (exp_le_exp.mpr (mul_le_mul_of_nonneg_left b tpos)).trans (by linarith [exp_pos (-t*f A)])
    · rw [abs_of_neg (lt_of_not_ge sign)] at b
      have bound := exp_le_exp.mpr (mul_le_mul_of_nonneg_left b tpos)
      rw [mul_neg,←neg_mul] at bound
      linarith only [bound,(exp_pos (t*f A))]
  have total : (B.card:ℝ)*exp (t*τ)≤∑ A∈S,(exp (t*f A)+exp (-t*f A)) := by
    calc _ = ∑ _A∈B,exp (t*τ) := by simp
         _ ≤ _ := sum_le_sum pt
         _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have frac := div_le_div_of_nonneg_right total (show (0:ℝ)≤S.card by positivity)
  rw [sum_add_distrib,add_div,mul_div_right_comm] at frac
  simp only [neg_mul,even_two.neg_pow] at down frac
  change (B.card:ℝ)/S.card≤2*exp (s*(t*s)^2-t*τ)
  rw [exp_sub,←mul_div_assoc,le_div_iff₀ (exp_pos _)]
  linarith only [frac,up,down]

theorem exponential_all {n s H : ℕ} (room : s≤Fintype.card (Cube n)) {ε η K : ℝ} (ep : 0<ε)
    (spos : 0< s) (hp : 0<η) (cap : η≤1) (small : 2*η*K≤ε)
    (size : (s:ℝ)^2≤K*(Fintype.card (Cube n):ℝ)) (cut : K≤ε*H) :
    let N : ℝ := Fintype.card (Cube n)
    ((full_failures n s (ε*N)).card:ℝ)/(slice n s).card≤
      2*(H+1:ℕ)*exp (-(η*ε*N)/(2*s)) := by
  classical
  dsimp only
  let N : ℝ := Fintype.card (Cube n)
  have npos : 0<N := by dsimp [N];positivity
  have sp : (0:ℝ)< s := by exact_mod_cast spos
  have budget : (s:ℝ)^2≤(ε*N)*H := by nlinarith only [size,mul_le_mul_of_nonneg_right cut npos.le]
  let τ := ε*N
  have sub : all_failures n s τ⊆(range (H+1)).biUnion (fun h => single_failures n s h τ) := by
    intro A hA
    obtain ⟨mem,h,bad⟩ := mem_filter.mp hA
    have early : h≤H := le_of_not_gt (fun late =>
      (not_lt_of_ge bad) (late_threshold room A mem (mul_pos ep npos) budget late))
    exact mem_biUnion.mpr ⟨h,mem_range.mpr (Nat.lt_succ_of_le early),mem_filter.mpr ⟨mem,bad⟩⟩
  have scalar : (s:ℝ)*((η/s)*s)^2-(η/s)*τ≤-(η*ε*N)/(2*s) := by
    rw [div_mul_cancel₀ _ (ne_of_gt sp)]
    dsimp [τ]
    field_simp [ne_of_gt sp]
    change (s:ℝ)^2≤K*N at size
    nlinarith only [mul_le_mul_of_nonneg_right size hp.le,
      mul_le_mul_of_nonneg_right small npos.le]
  have each (h : ℕ) : ((single_failures n s h τ).card:ℝ)/(slice n s).card≤
      2*exp (-(η*ε*N)/(2*s)) := by
    apply (exponential_single room h (t:=η/s) (τ:=τ) (div_nonneg hp.le sp.le)
      (by rwa [div_mul_cancel₀ _ (ne_of_gt sp)])).trans
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr scalar) (by norm_num)
  have num : ((all_failures n s τ).card:ℝ)≤∑ h∈range (H+1),((single_failures n s h τ).card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_biUnion_le ..)
  rw [centered_layer room]
  calc _ ≤ (∑ h∈range (H+1),((single_failures n s h τ).card:ℝ))/(slice n s).card :=
               div_le_div_of_nonneg_right num (by positivity)
       _ = _ := sum_div ..
       _ ≤ ∑ _h∈range (H+1),2*exp (-(η*ε*N)/(2*s)) := sum_le_sum (fun h _ => each h)
       _ = _ := by dsimp only [N];simp <;> ring

end Green51UniformSliceConcentration

#print axioms Green51UniformSliceConcentration.exponential_single
#print axioms Green51UniformSliceConcentration.exponential_all
