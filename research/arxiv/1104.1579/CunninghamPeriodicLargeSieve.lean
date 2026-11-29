import CunninghamCyclicFrequencyGap
import ThetaReciprocalLargeSieve

/-! Sampling a sum of short periodic functions on an initial interval. -/

namespace CunninghamChain.CyclicSieve

open Finset ZMod Arxiv.«2501.03234».ThetaReciprocalInversion

private lemma rational_phase {M : ℕ} [NeZero M] (h : ZMod M) (n : ℕ) :
    phase ((h.val:ℝ)/M) n = stdAddChar (-(h*(n:ZMod M))) := by
  rw [AddChar.map_neg_eq_inv,← natCast_zmod_val h,← Nat.cast_mul,stdAddChar_apply,
    toCircle_natCast,← Complex.exp_neg]
  unfold phase
  push_cast
  simp only [ZMod.natCast_zmod_val]
  congr 1
  ring

/-- The large-sieve constant depends on the largest component period, even when
their common period is much larger than the interval being sampled. -/
theorem periodic_sampling {ι : Type*} {M : ℕ} [NeZero M]
    (s : Finset ι) (f : ι → ZMod M → ℂ) (d : ι → ℕ) (Y X : ℕ)
    (sizes : ∀ i ∈ s, 0 < d i ∧ d i ≤ Y)
    (period : ∀ i ∈ s, ∀ x, f i (x+(d i:ZMod M)) = f i x) :
    (M:ℝ)*(∑ n ∈ range X, ‖∑ i ∈ s, f i (n:ZMod M)‖^2) ≤
      2*((X:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) *
        ∑ x : ZMod M, ‖∑ i ∈ s, f i x‖^2 := by
  classical
  let F : ZMod M → ℂ := ∑ i ∈ s, f i
  let a := dft.symm F
  let S := univ.filter fun h : ZMod M => a h ≠ 0
  let t (h : ZMod M) : ℝ := h.val / M
  have values (x : ZMod M) : F x = ∑ i ∈ s, f i x := by simp [F]
  have support (h : ZMod M) (hh : h ∈ S) : ∃ i ∈ s, M ∣ h.val*d i := by
    have nz := (mem_filter.mp hh).2
    have decomp : a h = ∑ i ∈ s, dft.symm (f i) h := by simp [a,F]
    rw [decomp] at nz
    obtain ⟨i,im,hi⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact ⟨i,im,frequency_divides (f i) (d i) (period i im) h hi⟩
  have gap (h : ZMod M) (hh : h∈S) (j : ZMod M) (jj : j∈S) (ne : h≠j) :
      1 ≤ (Y^2:ℕ)*|t h-t j| := by
    obtain ⟨i,im,hd⟩ := support h hh
    obtain ⟨l,lm,je⟩ := support j jj
    exact bounded_period_gap ne (sizes i im).1 (sizes l lm).1 (sizes i im).2 (sizes l lm).2 hd je
  have synth (n : ℕ) : ∑ h ∈ S, a h * phase (t h) n = F (n:ZMod M) := by
    rw [show ∑ h ∈ S, a h * phase (t h) n = ∑ h, a h * phase (t h) n from
      sum_filter_of_ne fun h _ hz => left_ne_zero_of_mul hz]
    simp only [t,rational_phase,mul_comm (a _)]
    exact congrFun (dft.apply_symm_apply F) (n:ZMod M)
  have strip : ∑ h ∈ S, ‖a h‖^2 = ∑ h, ‖a h‖^2 := sum_filter_of_ne fun h _ nz hz =>
    nz (by rw [hz]; simp)
  have bound := Arxiv.«2501.03234».ThetaReciprocalLargeSieve.separated_sieve S a t X (Y^2)
    (fun h _ => ⟨by dsimp [t]; positivity, (div_le_one (by exact_mod_cast NeZero.pos M)).mpr
      (by exact_mod_cast h.val_lt.le)⟩) gap
  rw [strip] at bound
  simp only [synth] at bound
  simp only [← values]
  calc
    _ ≤ (M:ℝ)*(2*((X:ℝ)+2*(Y^2:ℕ)*harmonic (Y^2)) * ∑ h, ‖a h‖^2) :=
      mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg M)
    _ = _ := by rw [mul_left_comm,inverse_energy F]

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.periodic_sampling
