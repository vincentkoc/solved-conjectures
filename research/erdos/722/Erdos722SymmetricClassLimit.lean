import Erdos722SymmetricClassSandwich

/-! # Leading asymptotic count for symmetric point-isomorphism classes -/
namespace Erdos722.PathTransport
open Finset Filter Topology QuadCompletion QuadSwitch FourPoint
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

/-- Normalize the count by twice the hyperplane fixed mass divided by the
order of the translation group. -/
def normalizedSymCount (q N : ℕ) : ℝ := ((N*4^(2^(q+1)):ℕ):ℝ)/(2*hyperplaneTerm q)

private theorem real_sandwich {a b g h k e l : ℝ} (hh : 0<h) (hk : 0<k)
    (lo : 2*h≤a*g+2*e) (hi : b*g≤2*(h+l)) (ae : k*e≤h) (al : k*l≤h) :
    1-k⁻¹≤a*g/(2*h) ∧ b*g/(2*h)≤1+k⁻¹ := by
  have hp : 0<2*h := by positivity
  have inv : k*k⁻¹=1 := mul_inv_cancel₀ hk.ne'
  constructor
  · apply (le_div_iff₀ hp).mpr
    apply (mul_le_mul_iff_right₀ hk).mp
    nlinarith only [mul_le_mul_of_nonneg_left lo hk.le,ae,congrArg (·*h) inv]
  · apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul_iff_right₀ hk).mp
    nlinarith only [mul_le_mul_of_nonneg_left hi hk.le,al,congrArg (·*h) inv]

theorem normalized_symmetric_bounds {q : ℕ} (hq : 5≤q) :
    let a := (involutionClasses q (by omega)).card
    let b := (symmetricClasses q (by omega)).card
    1-((2:ℝ)^q)⁻¹≤normalizedSymCount q a ∧
      normalizedSymCount q a≤normalizedSymCount q b ∧ normalizedSymCount q b≤1+((2:ℝ)^q)⁻¹ := by
  let M := pathArray (q+1) (by omega : 3≤q+1)
  let H := hyperplaneTerm q
  let E := pairMass M+offPlaneMass q M
  let L := lowerTerms q
  let G := 4^(2^(q+1))
  let A := (involutionClasses q (by omega)).card
  let B := (symmetricClasses q (by omega)).card
  have bounds := class_sandwich (q:=q) (by omega)
  change 2*H≤A*G+2*E ∧ B*G≤2*(H+L) at bounds
  have small := symmetry_error_small hq M
  change 2^q*(E+L)≤H at small
  rw [mul_add] at small
  have cutE : 2^q*E≤H := by omega
  have cutL : 2^q*L≤H := by omega
  have lower : (2:ℝ)*H≤(A:ℝ)*G+2*E := by exact_mod_cast bounds.1
  have upper : (B:ℝ)*G≤2*((H:ℝ)+L) := by exact_mod_cast bounds.2
  have hpos : 0<(H:ℝ) := by exact_mod_cast plane_term_positive q
  obtain ⟨lo,hi⟩ := real_sandwich (k:=(2:ℝ)^q) hpos (by positivity) lower upper
    (by exact_mod_cast cutE) (by exact_mod_cast cutL)
  have ab : A≤B := card_le_card (involution_subset q (by omega))
  have mid : (A:ℝ)*G/(2*H)≤(B:ℝ)*G/(2*H) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ab) (Nat.cast_nonneg _)
  change 1-_≤normalizedSymCount q A ∧ normalizedSymCount q A≤normalizedSymCount q B ∧ normalizedSymCount q B≤_
  simpa only [normalizedSymCount,Nat.cast_mul,G,H] using And.intro lo (And.intro mid hi)

/-- Both counts are asymptotic to twice the single-hyperplane term divided
by the group order, and their ratio tends to one. -/
theorem symmetric_class_limits :
    let a (k : ℕ) := (involutionClasses (k+2) (by omega)).card
    let b (k : ℕ) := (symmetricClasses (k+2) (by omega)).card
    Tendsto (fun k => normalizedSymCount (k+2) (a k)) atTop (𝓝 1) ∧
      Tendsto (fun k => normalizedSymCount (k+2) (b k)) atTop (𝓝 1) ∧
      Tendsto (fun k => (a k:ℝ)/b k) atTop (𝓝 1) := by
  let a (k : ℕ) := (involutionClasses (k+2) (by omega)).card
  let b (k : ℕ) := (symmetricClasses (k+2) (by omega)).card
  have decay : Tendsto (fun k : ℕ => ((2:ℝ)^(k+2))⁻¹) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num)).comp
      (tendsto_add_atTop_nat 2)
    simpa only [Function.comp_def,one_div,inv_pow] using h
  have low := tendsto_const_nhds (x:=(1:ℝ)) |>.sub decay
  have high := tendsto_const_nhds (x:=(1:ℝ)) |>.add decay
  have both : ∀ᶠ k : ℕ in atTop,
      1-((2:ℝ)^(k+2))⁻¹≤normalizedSymCount (k+2) (a k) ∧
      normalizedSymCount (k+2) (a k)≤normalizedSymCount (k+2) (b k) ∧
      normalizedSymCount (k+2) (b k)≤1+((2:ℝ)^(k+2))⁻¹ := by
    filter_upwards [eventually_ge_atTop 3] with k hk
    exact normalized_symmetric_bounds (q:=k+2) (by omega)
  have limA : Tendsto (fun k => normalizedSymCount (k+2) (a k)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using low) (by simpa using high)
      (both.mono fun _ h => h.1) (both.mono fun _ h => h.2.1.trans h.2.2)
  have limB : Tendsto (fun k => normalizedSymCount (k+2) (b k)) atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using low) (by simpa using high)
      (both.mono fun _ h => h.1.trans h.2.1) (both.mono fun _ h => h.2.2)
  refine ⟨limA,limB,?_⟩
  have ratio := limA.div limB (by norm_num : (1:ℝ)≠0)
  have cancel (k) : normalizedSymCount (k+2) (a k)/normalizedSymCount (k+2) (b k)=(a k:ℝ)/b k := by
    have h : (hyperplaneTerm (k+2):ℝ)≠0 := (Nat.cast_pos.mpr (plane_term_positive _) : (0:ℝ)<_).ne'
    simp only [normalizedSymCount,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  change Tendsto (fun k => normalizedSymCount (k+2) (a k)/normalizedSymCount (k+2) (b k)) atTop (𝓝 (1/1)) at ratio
  simpa only [cancel,div_one] using ratio

#print axioms normalizedSymCount
#print axioms normalized_symmetric_bounds
#print axioms symmetric_class_limits
end
end Erdos722.PathTransport
