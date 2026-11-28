import Green33RobustSlotBounds
import Green33RobustDoubleLift

open Finset Filter Green33LayerSlides
open scoped Topology
namespace Green33RobustKernel

/-- Express a size limit in quotient or ambient units. -/
theorem change_scale {ι : Type*} {l : Filter ι} (m : ι → ℕ+) (k : ι → ℝ)
    (K : ℝ) (kp : 0 < K) (L : ℝ) :
    Tendsto (fun i => k i/Real.sqrt (K*(m i : ℝ))) l (𝓝 L) ↔
    Tendsto (fun i => k i/Real.sqrt (m i)) l (𝓝 (L*Real.sqrt K)) := by
  have sp := Real.sqrt_pos.mpr kp
  have scale (i : ι) : k i/Real.sqrt (K*(m i : ℝ))*Real.sqrt K = k i/Real.sqrt (m i) := by
    rw [Real.sqrt_mul kp.le]
    field_simp
  constructor
  · intro h
    exact (h.mul_const _).congr scale
  · intro h
    have out := h.div_const (Real.sqrt K)
    rw [mul_div_cancel_right₀ _ sp.ne'] at out
    exact out.congr fun i => by rw [←scale,mul_div_cancel_right₀ _ sp.ne']
#print axioms change_scale

/-- Any finite limiting size coefficient for mean-full families is at
least √3 at kernel order two and √(8/3) at kernel order three. Size is
normalized by the square root of the ambient group order. -/
theorem small_kernel_floor {ι : Type*} {l : Filter ι} [l.NeBot] {H : ι → Type*}
    [∀ i, AddCommGroup (H i)] [∀ i, Fintype (H i)] [∀ i, DecidableEq (H i)]
    (m : ι → ℕ+) (π : ∀ i, H i →+ ZMod (m i)) (onto : ∀ i, Function.Surjective (π i))
    (K : ℕ) (small : K=2 ∨ K=3) (degree : ∀ i, Fintype.card (π i).ker=K)
    (T : ∀ i, Finset (H i)) (grow : Tendsto (fun i => (m i).val) l atTop) (L : ℝ)
    (size : Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt ((K : ℝ)*(m i : ℝ))) l (𝓝 L))
    (mean : Tendsto (fun i => meanCoverage (π i) (T i)) l (𝓝 1)) :
    (if K=2 then Real.sqrt 3 else Real.sqrt (8/3)) ≤ L := by
  let D : ℝ := if K=2 then 6 else 8
  have kp : 0 < (K : ℝ) := by rcases small with rfl|rfl <;> norm_num
  have limit := (change_scale m (fun i => ((T i).card : ℝ)) _ kp _).mp size
  have big := limit.eventually (ge_mem_nhds (lt_add_one _))
  have viable := (mean_full_iff_viable m π onto T K (.of_forall fun i => (degree i).le) grow _ big).mp mean
  have cap (i : ι) : D*((viableRows (π i) (T i)).card : ℝ) ≤ ((T i).card : ℝ)^2 := by
    rcases small with rfl|rfl
    · have h := double_slot_bound (π i) (onto i) (T i) (degree i)
      change 6*_ ≤ _
      linarith [sq_nonneg (((labelsOfSize (π i) (T i) 1).card : ℝ)-(labelsOfSize (π i) (T i) 2).card),
        Nat.cast_nonneg (α:=ℝ) (labelsOfSize (π i) (T i) 2).card]
    · have h := (triple_extraction (π i) (onto i) (T i) (degree i)).2.1
      change 8*_ ≤ _
      linarith [sq_nonneg (((T i).card : ℝ)-2*(thickLabels (π i) (T i)).card)]
  have h : D*1 ≤ (L*Real.sqrt K)^2 := by
    apply le_of_tendsto_of_tendsto' (viable.const_mul D) (limit.pow 2)
    intro i
    rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),←mul_div_assoc]
    exact div_le_div_of_nonneg_right (cap i) (Nat.cast_nonneg _)
  rw [mul_pow,Real.sq_sqrt kp.le,mul_one] at h
  have pos : 0 ≤ L := ge_of_tendsto' size fun i => by positivity
  rcases small with rfl|rfl
  · change 6 ≤ _ at h
    change Real.sqrt 3 ≤ L
    apply (Real.sqrt_le_left pos).mpr
    norm_num at h
    linarith
  · change 8 ≤ _ at h
    change Real.sqrt (8/3) ≤ L
    apply (Real.sqrt_le_left pos).mpr
    norm_num at h
    linarith
#print axioms small_kernel_floor
end Green33RobustKernel
