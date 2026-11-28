import Green33RobustSlotBounds

open Finset Filter Green33LayerSlides Green33ApproximateCovers
open scoped Pointwise Topology
namespace Green33RobustKernel

/-- The endpoint quotient extraction works for any finite abelian
ambient groups mapping onto the growing cyclic quotients. -/
theorem kernel_three_quotient {ι : Type*} {l : Filter ι} {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (m : ι → ℕ+) (π : ∀ i, H i →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i))
    (degree : ∀ i, Fintype.card (π i).ker=3) (T : ∀ i, Finset (H i))
    (grow : Tendsto (fun i => (m i).val) l atTop)
    (size : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (m i)) l (𝓝 (2*Real.sqrt 2)))
    (mean : Tendsto (fun i => meanCoverage (π i) (T i)) l (𝓝 1)) :
    Tendsto (fun i => ((thickLabels (π i) (T i)).card : ℝ)/Real.sqrt (m i)) l (𝓝 (Real.sqrt 2)) ∧
    Tendsto (fun i => ((strictSums (thickLabels (π i) (T i)))ᶜ.card : ℝ)/(m i : ℝ)) l (𝓝 0) := by
  let k (i : ι) : ℝ := (T i).card
  let p (i : ι) : ℝ := (thickLabels (π i) (T i)).card
  let v (i : ι) : ℝ := (viableRows (π i) (T i)).card
  let w (i : ι) : ℝ := (strictSums (thickLabels (π i) (T i))).card
  let f (i : ι) := (k i-2*p i)/Real.sqrt (m i)
  have big := size.eventually (ge_mem_nhds (lt_add_one (2*Real.sqrt 2)))
  have viable := (mean_full_iff_viable m π onto T 3 (.of_forall fun i => (degree i).le) grow _ big).mp mean
  have sqsize := size.pow 2
  simp only [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ)≤2)] at sqsize
  have err : Tendsto (fun i => 2*(k i^2/(m i : ℝ)-8*(v i/(m i : ℝ)))) l (𝓝 0) := by
    convert (sqsize.sub (viable.const_mul 8)).const_mul 2 using 1
    norm_num
  have mp (i : ι) : 0 < (m i : ℝ) := by exact_mod_cast (m i).property
  have paid (i : ι) := triple_extraction (π i) (onto i) (T i) (degree i)
  have id (i : ι) : (f i)^2 = (k i-2*p i)^2/(m i : ℝ) := by
    dsimp only [f]
    rw [div_pow,Real.sq_sqrt (mp i).le]
  have f2 : Tendsto (fun i => (f i)^2) l (𝓝 0) := by
    apply squeeze_zero (fun i => sq_nonneg _) _ err
    intro i
    rw [id,←mul_div_assoc,←sub_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (paid i).2.1 (mp i).le
  have f0 : Tendsto f l (𝓝 0) := by
    have pos (i : ι) : 0 ≤ f i := div_nonneg (paid i).1 (Real.sqrt_nonneg _)
    simpa only [Real.sqrt_sq (pos _),Real.sqrt_zero] using f2.sqrt
  constructor
  · have h := (size.sub f0).div_const 2
    rw [sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ)≠0)] at h
    apply h.congr
    intro i
    change (k i/_-(k i-2*p i)/_)/2 = p i/_
    ring
  · have top := (viable.const_sub 1).add (f2.div_const 4)
    simp only [sub_self,zero_div,add_zero] at top
    apply squeeze_zero (fun i => by positivity) _ top
    intro i
    rw [card_compl, Nat.cast_sub (card_le_univ _),ZMod.card,id]
    change ((m i : ℝ)-w i)/(m i : ℝ) ≤ 1-v i/(m i : ℝ)+(k i-2*p i)^2/(m i : ℝ)/4
    have h := (paid i).2.2
    change 4*(v i-w i) ≤ (k i-2*p i)^2 at h
    field_simp [ne_of_gt (mp i)]
    linarith
#print axioms kernel_three_quotient
end Green33RobustKernel
