import ThetaPrefixCylinderMoment

/-! Endpoint control of fractional cylinder length by raw inverse-Jacobian iterates. -/
noncomputable section
open Set Finset Real
namespace Arxiv.«2501.03234».ThetaPrefixEndpointMoment
open ThetaPrefixDigitCells ThetaPrefixWordMass ThetaPrefixCellIntegral ThetaPrefixCylinderMoment

def value {K : ℕ} : {t : ℕ} → Word K t → ℝ → ℝ
  | 0, _, x => x
  | _+1, w, x => point w.2 (value w.1 x)
def amplitude {K : ℕ} : {t : ℕ} → Word K t → ℝ → ℝ
  | 0, _, _ => 1
  | _+1, w, x => amplitude w.1 x * point w.2 (value w.1 x)

lemma point_mem {K : ℕ} (d : Digit K) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : point d x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨i,b⟩ := d
  cases b
  · exact dec_mem _ hx
  · exact inc_mem _ hx

lemma value_mem {K t : ℕ} (w : Word K t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : value w x ∈ Icc (0 : ℝ) 1 := by
  induction t with
  | zero => exact hx
  | succ t ih => exact point_mem _ (ih w.1)

lemma amplitude_nonneg {K t : ℕ} (w : Word K t) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ amplitude w x := by
  induction t with
  | zero => exact zero_le_one
  | succ t ih => exact mul_nonneg (ih w.1) (point_mem _ (value_mem w.1 hx)).1

lemma chord {K : ℕ} (d : Digit K) {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |point d x-point d y| = |x-y| *(point d x*point d y) := by
  obtain ⟨i,b⟩ := d
  let z : ℝ := 2*((i.val : ℝ)+1)
  have hz : 2 ≤ z := by dsimp [z]; linarith [Nat.cast_nonneg (α := ℝ) i.val]
  cases b
  · change |(z+x)⁻¹-(z+y)⁻¹| = |x-y| *(_*_)
    rw [show (z+x)⁻¹-(z+y)⁻¹ = (y-x)*((z+x)⁻¹*(z+y)⁻¹) by field_simp [show z+x ≠ 0 by linarith [hx.1],show z+y ≠ 0 by linarith [hy.1]]; ring,
      abs_mul,abs_sub_comm y x,abs_of_nonneg (show 0 ≤ (z+x)⁻¹*(z+y)⁻¹ by positivity [hx.1,hy.1])]
    rfl
  · change |(z-x)⁻¹-(z-y)⁻¹| = |x-y| *(_*_)
    rw [show (z-x)⁻¹-(z-y)⁻¹ = (x-y)*((z-x)⁻¹*(z-y)⁻¹) by field_simp [show z-x ≠ 0 by linarith [hx.2],show z-y ≠ 0 by linarith [hy.2]]; ring,
      abs_mul,abs_of_nonneg (show 0 ≤ (z-x)⁻¹*(z-y)⁻¹ from mul_nonneg (inv_nonneg.mpr (by linarith [hx.2])) (inv_nonneg.mpr (by linarith [hy.2])))]
    rfl

lemma endpoints {K t : ℕ} (w : Word K t) :
    (value w 0 = (cell w).lo ∧ value w 1 = (cell w).hi) ∨
    (value w 0 = (cell w).hi ∧ value w 1 = (cell w).lo) := by
  induction t with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ t ih =>
    rcases w with ⟨v,⟨i,b⟩⟩
    rcases ih v with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> cases b <;> simp [value,cell,branch,point,h₀,h₁]

lemma word_length {K t : ℕ} (w : Word K t) : len (cell w) = amplitude w 0 * amplitude w 1 := by
  have diff {n : ℕ} (v : Word K n) : |value v 0-value v 1| = amplitude v 0 * amplitude v 1 := by
    induction n with
    | zero => norm_num [value,amplitude]
    | succ n ih =>
      rcases v with ⟨v,d⟩
      simp only [value,amplitude]
      rw [chord d (value_mem v (by norm_num)) (value_mem v (by norm_num)),ih v]
      ring
  have h := diff w
  obtain ⟨a,b⟩|⟨a,b⟩ := endpoints w
  · rwa [a,b,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (cell w).ordered.le)] at h
  · rwa [a,b,abs_of_nonneg (sub_nonneg.mpr (cell w).ordered.le)] at h

def raw (K : ℕ) (a : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∑ d : Digit K, ((point d x)^2)^a*f (point d x)

lemma partition (K t : ℕ) (a : ℝ) (f : ℝ → ℝ) {x : ℝ} (_hx : x ∈ Icc (0 : ℝ) 1) :
    (∑ w : Word K t, ((amplitude w x)^2)^a*f (value w x)) = (raw K a)^[t] f x := by
  induction t generalizing f with
  | zero => change (∑ _ : Unit, ((1 : ℝ)^2)^a*f x) = f x; simp
  | succ t ih =>
    change (∑ w : Word K t × Digit K, ((amplitude w.1 x*point w.2 (value w.1 x))^2)^a*
      f (point w.2 (value w.1 x))) = _
    rw [Fintype.sum_prod_type,Function.iterate_succ_apply,← ih (raw K a f)]
    apply sum_congr rfl
    intro v _
    simp only [mul_pow,Real.mul_rpow (sq_nonneg _) (sq_nonneg _),raw,mul_sum,mul_assoc]

theorem length_sum (K t : ℕ) (a : ℝ) :
    (∑ w : Word K t, (len (cell w))^a) ≤
      ((raw K a)^[t] (fun _ => 1) 0+(raw K a)^[t] (fun _ => 1) 1)/2 := by
  have h (w : Word K t) : 2*(len (cell w))^a ≤ ((amplitude w 0)^2)^a + ((amplitude w 1)^2)^a := by
    have h₀ := amplitude_nonneg w (x := 0) (by norm_num)
    have h₁ := amplitude_nonneg w (x := 1) (by norm_num)
    rw [word_length,Real.mul_rpow h₀ h₁,pow_two (amplitude w 0),pow_two (amplitude w 1),
      Real.mul_rpow h₀ h₀,Real.mul_rpow h₁ h₁]
    nlinarith only [sq_nonneg ((amplitude w 0)^a-(amplitude w 1)^a)]
  have hs := sum_le_sum (s := univ) (fun w _ => h w)
  rw [← mul_sum,sum_add_distrib] at hs
  have h₀ := partition K t a (fun _ => 1) (x := 0) (by norm_num)
  have h₁ := partition K t a (fun _ => 1) (x := 1) (by norm_num)
  simp only [mul_one] at h₀ h₁
  linarith only [hs,h₀,h₁]

#print axioms word_length
#print axioms length_sum
end Arxiv.«2501.03234».ThetaPrefixEndpointMoment
