import Mathlib

/-! A nonzero cubic correction prevents three integer samples on a fixed geometric progression. -/
noncomputable section
open Filter Real
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

def expansion (y a b c : ℝ) := a*y + b/y + c/y^3

def detLimit (g a b : ℝ) := a*b*(g^2+1/g^2-2)

def detCorrection (g a b v c₀ c₁ c₂ : ℝ) :=
  a*(c₂/g^6+c₀*g^2-2*c₁/g^2) +
    v^2*b*(c₂/g^6+c₀/g^2-2*c₁/g^4) + v^4*(c₀*c₂-c₁^2)/g^6

theorem determinant_identity {g y : ℝ} (hg : g≠0) (hy : y≠0) (a b c₀ c₁ c₂ : ℝ) :
    ((expansion y a b c₀ * expansion (g^2*y) a b c₂ -
       (expansion (g*y) a b c₁)^2)-detLimit g a b)*y^2 =
      detCorrection g a b (1/y) c₀ c₁ c₂ := by
  unfold expansion detLimit detCorrection
  field_simp
  ring

theorem positive_correction {g a c : ℝ} (hg : 1<g) (ha : 0<a) (hc : 0<c) (b : ℝ) :
    0<detCorrection g a b 0 c c c := by
  have gp : 0<g := by linarith
  have h4 : 1<g^4 := one_lt_pow₀ hg (by decide)
  have eq : detCorrection g a b 0 c c c = a*c*(g^4-1)^2/g^6 := by
    unfold detCorrection
    field_simp
    ring
  rw [eq]
  positivity

theorem no_integer_triples {g a b c : ℝ} (hg : 1<g) (ha : 0<a) (hc : 0<c)
    (y c₀ c₁ c₂ : ℕ → ℝ) (hy : Tendsto y atTop atTop)
    (h₀ : Tendsto c₀ atTop (𝓝 c)) (h₁ : Tendsto c₁ atTop (𝓝 c)) (h₂ : Tendsto c₂ atTop (𝓝 c)) :
    ∀ᶠ j in atTop, ¬∃ r s t : ℤ,(r:ℝ)=expansion (y j) a b (c₀ j) ∧
      (s:ℝ)=expansion (g*y j) a b (c₁ j) ∧ (t:ℝ)=expansion (g^2*y j) a b (c₂ j) := by
  let D := detLimit g a b
  let F := fun j => detCorrection g a b (1/y j) (c₀ j) (c₁ j) (c₂ j)
  let C := detCorrection g a b 0 c c c
  have hInv : Tendsto (fun j => 1/y j) atTop (𝓝 0) := by simp only [one_div];exact hy.inv_tendsto_atTop
  have lim : Tendsto F atTop (𝓝 C) := by
    dsimp [F,C,detCorrection]
    exact ((((h₂.div_const _).add (h₀.mul_const _)).sub ((h₁.const_mul _).div_const _)).const_mul _ |>.add
      (((hInv.pow 2).mul_const _).mul (((h₂.div_const _).add (h₀.div_const _)).sub ((h₁.const_mul _).div_const _)))).add
      (((hInv.pow 4).mul ((h₀.mul h₂).sub (h₁.pow 2))).div_const _)
  have posC : 0<C := positive_correction hg ha hc b
  have zero : Tendsto (fun j => F j*(1/y j)^2) atTop (𝓝 0) := by
    simpa using lim.mul (hInv.pow 2)
  have limit := tendsto_const_nhds (x:=D) |>.add zero
  have floor : D<(⌊D⌋+1:ℤ) := by exact_mod_cast Int.lt_floor_add_one D
  have ub : ∀ᶠ j in atTop,D+F j*(1/y j)^2<(⌊D⌋+1:ℤ) :=
    (by simpa only [add_zero] using limit : Tendsto _ _ (𝓝 D)).eventually_lt_const floor
  filter_upwards [lim.eventually_const_lt posC,ub,hy.eventually_gt_atTop 0] with j pos up yp
  rintro ⟨r,s,t,hr,hs,ht⟩
  let k : ℤ := r*t-s^2
  have eq : ((k:ℝ)-D)*(y j)^2=F j := by
    simpa only [k,Int.cast_sub,Int.cast_mul,Int.cast_pow,hr,hs,ht,D,F] using
      determinant_identity (by linarith : g≠0) yp.ne' a b (c₀ j) (c₁ j) (c₂ j)
  have e : (k:ℝ)=D+F j*(1/y j)^2 := by rw [←eq];field_simp;ring
  have lt : D<(k:ℝ) := by rw [e];exact lt_add_of_pos_right _ (mul_pos pos (by positivity))
  have low := Int.floor_le D
  have hi : k<⌊D⌋+1 := by exact_mod_cast (e.trans_lt up)
  have high : (k:ℝ)≤(⌊D⌋:ℤ) := by exact_mod_cast (by omega : k≤⌊D⌋)
  linarith

end Arxiv.«2607.05739».PhaseDeterminant
end

/- Invert a logarithmic phase through its cubic correction in the physical index. -/
noncomputable section
open Real Filter Finset
open scoped Topology
namespace Arxiv.«2607.05739».PhaseDeterminant

def expError (s : ℝ) := (Real.exp s-1-s-s^2/2)/s^2

theorem expError_limit : Tendsto expError (𝓝 0) (𝓝 0) := by
  have h := (Real.exp_sub_sum_range_succ_isLittleO_pow 2).tendsto_div_nhds_zero
  apply h.congr
  intro s
  simp [expError,Finset.sum_range_succ,Nat.factorial_succ]
  ring

theorem expError_identity (s : ℝ) : Real.exp s = 1+s+s^2*(1/2+expError s) := by
  by_cases h : s=0
  · simp [h]
  · unfold expError
    field_simp
    ring

private theorem invert_algebra {v q A S : ℝ} (vp : v≠0) (qp : q≠0)
    (f : q=1+A*(1/v)^2+S*(1/v)^4) :
    (2*v-2*(v*q)+2*A/(v*q))*(v*q)^3 = -2*S*q^3-2*A*(A+S*(1/v)^2)*q^2 := by
  have r4 : v^4*(1-q) = -A*v^2-S := by rw [f];field_simp;ring
  have r2 : v^2*(1-q) = -(A+S*(1/v)^2) := by rw [f];field_simp;ring
  calc
    _ = 2*(v^4*(1-q))*q^3+2*A*v^2*q^2 := by field_simp
    _ = -2*S*q^3+2*A*q^2*(v^2*(1-q)) := by rw [r4];ring
    _ = _ := by rw [r2];ring

theorem inverse_cubic {v s : ℕ → ℝ} {A B : ℝ} (hv : Tendsto v atTop atTop)
    (hV : Tendsto (fun j => (v j)^4*(s j-A/(v j)^2)) atTop (𝓝 B)) :
    let y := fun j => v j*Real.exp (s j)
    Tendsto (fun j => (2*v j-2*y j+2*A/y j)*(y j)^3) atTop (𝓝 (-2*(B+3*A^2/2))) := by
  intro y
  let V := fun j => (v j)^4*(s j-A/(v j)^2)
  let u := fun j => 1/v j
  let U := fun j => A+V j*(u j)^2
  let S := fun j => V j+(U j)^2*(1/2+expError (s j))
  let Q := fun j => Real.exp (s j)
  have ev := hv.eventually_gt_atTop 0
  have hu : Tendsto u atTop (𝓝 0) := by simp only [u,one_div];exact hv.inv_tendsto_atTop
  have hU : Tendsto U atTop (𝓝 A) := by simpa [U] using (hV.mul (hu.pow 2)).const_add A
  have su (j : ℕ) (pos : 0<v j) : s j=U j*(u j)^2 := by dsimp [U,V,u]; field_simp; ring
  have hs : Tendsto s atTop (𝓝 0) := by
    have H := hU.mul (hu.pow 2)
    simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero] at H
    exact H.congr' (ev.mono fun j hj => (su j hj).symm)
  have hQ : Tendsto Q atTop (𝓝 1) := by simpa only [Q, Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hs
  have hS : Tendsto S atTop (𝓝 (B+A^2/2)) := by
    convert hV.add ((hU.pow 2).mul ((expError_limit.comp hs).const_add (1/2:ℝ))) using 1 <;> first | rfl | ring
  have qeq (j : ℕ) (pos : 0<v j) : Q j=1+A*(u j)^2+S j*(u j)^4 := by
    rw [show Q j=Real.exp (s j) by rfl,expError_identity]
    dsimp only [S]
    have t := su j pos
    have d : (V j)*(u j)^4=s j-A*(u j)^2 := by dsimp [V,u];field_simp
    linear_combination -d + (1/2+expError (s j))*(s j+U j*(u j)^2)*t
  let W := fun j => A+S j*(u j)^2
  have hW : Tendsto W atTop (𝓝 A) := by simpa [W] using (hS.mul (hu.pow 2)).const_add A
  have formula (j : ℕ) (pos : 0<v j) :
      (2*v j-2*y j+2*A/y j)*(y j)^3 =
      -2*S j*(Q j)^3-2*A*W j*(Q j)^2 := by
    exact invert_algebra pos.ne' (Real.exp_pos _).ne' (qeq j pos)
  have H := ((hS.const_mul (-2)).mul (hQ.pow 3)).sub ((hW.const_mul (2*A)).mul (hQ.pow 2))
  convert H.congr' (ev.mono fun j hj => (formula j hj).symm) using 2 <;> ring

end Arxiv.«2607.05739».PhaseDeterminant
end

#print axioms Arxiv.«2607.05739».PhaseDeterminant.determinant_identity
#print axioms Arxiv.«2607.05739».PhaseDeterminant.positive_correction
#print axioms Arxiv.«2607.05739».PhaseDeterminant.no_integer_triples
#print axioms Arxiv.«2607.05739».PhaseDeterminant.expError_limit
#print axioms Arxiv.«2607.05739».PhaseDeterminant.expError_identity
#print axioms Arxiv.«2607.05739».PhaseDeterminant.inverse_cubic
