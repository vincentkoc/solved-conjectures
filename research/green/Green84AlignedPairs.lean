import Green84LittlewoodLagWindows

/-! In an even-length signing, control the fraction of aligned equal pairs
(1,2), (3,4), … by its one-based Fourier fourth moment or peak. -/

open Finset Real Green84 Green84ParityCovariance Green84SignedLagSections Green84LiteralParityTests
open Green84HarmonicLagWindows Green84LittlewoodLagWindows

namespace Green84AlignedPairs

def agreements (n : ℕ) (f : ℕ → ℤ) : ℕ :=
  ((range n).filter (fun j => f (2*j+1)=f (2*j+2))).card

theorem adjacent {n : ℕ} {f : ℕ → ℤ} (hf : IsSignOn (2*n) f) :
    corr (2*n) f 1 1=2*agreements n f-(n:ℝ) := by
  let s := Icc 1 (2*n)
  have window_eq : s.filter (fun j => j+1 ∈ s ∧ j%2=1)=(range n).image mode := by
    ext j
    simp only [s,mem_filter, mem_Icc, mem_image, mem_range]
    constructor
    · rintro ⟨h,h',ho⟩
      exact ⟨j/2,by omega,by dsimp [mode]; omega⟩
    · rintro ⟨i,hi,rfl⟩
      dsimp [mode]
      omega
  have corr_eq : corr (2*n) f 1 1=∑ j ∈ range n,coeff f (2*j+2)*coeff f (2*j+1) := by
    unfold corr sectionLag
    change (∑ j ∈ s,if j+1∈s ∧ j%2=1 then _ else 0)=_
    rw [← sum_filter,window_eq,sum_image (fun _ _ _ _ h => injective_mode h)]
    rfl
  have v (j : ℕ) (hj : j ∈ range n) :
      coeff f (2*j+2)*coeff f (2*j+1)=2*(if f (2*j+1)=f (2*j+2) then (1:ℝ) else 0)-1 := by
    have t := mem_range.mp hj
    have h1 := hf (2*j+1) (mem_Icc.mpr (by omega))
    have h2 := hf (2*j+2) (mem_Icc.mpr (by omega))
    rcases h1 with h1|h1 <;> rcases h2 with h2|h2 <;> norm_num [coeff,h1,h2]
  rw [corr_eq,sum_congr rfl v,sum_sub_distrib,← mul_sum]
  simp [agreements,sum_boole]

theorem agreement_fraction {n : ℕ} {f : ℕ → ℤ} (hn : 0 < n) (hf : IsSignOn (2*n) f)
    {η : ℝ} (hη : fourth (2*n) f ≤ (1+η)*(2*(n:ℝ))^2) :
    |(agreements n f:ℝ)/n-1/2| ≤ 1/π+√((1-(2/π)^2)*η)/2 := by
  have h := normalized hf (by omega) (by simpa using hη) (d:=1) (by decide) 1 (by decide)
  rw [adjacent hf] at h
  push_cast at h
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have scale : (agreements n f:ℝ)/n-1/2=(2*(2*(agreements n f:ℝ)-n))/(2*n)/2 := by
    field_simp
  rw [scale,abs_div,abs_div,abs_of_pos (by positivity : (0:ℝ)<2*n),abs_of_pos (by norm_num : (0:ℝ)<2)]
  calc
    _ ≤ (2/π+√((1-(2/π)^2)*η))/2 := div_le_div_of_nonneg_right h (by norm_num)
    _ = _ := by ring

theorem agreement_peak {n : ℕ} {f : ℕ → ℤ} (hn : 0 < n) (hf : IsSignOn (2*n) f)
    (ε : ℝ) (peak : ∀ x : ℝ, ‖fourierSum (2*n) f x‖ ≤ (1+ε)*√(2*n:ℝ)) :
    |(agreements n f:ℝ)/n-1/2| ≤ 1/π+√((1-(2/π)^2)*((1+ε)^2-1))/2 := by
  apply agreement_fraction hn hf
  have h := peak_fourth hf (1+ε) (by simpa using peak)
  push_cast at h
  linarith only [h]

open Filter Topology in
theorem eventual_agreement {f : ℕ → ℕ → ℤ} {η : ℕ → ℝ} (hlim : Tendsto η atTop (𝓝 0))
    (signs : ∀ᶠ n in atTop, IsSignOn (2*n) (f n))
    (moments : ∀ᶠ n in atTop, fourth (2*n) (f n) ≤ (1+η n)*(2*(n:ℝ))^2) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      |(agreements n (f n):ℝ)/n-1/2| < 1/π+δ := by
  intro δ hδ
  have ht : Tendsto (fun n => √((1-(2/π)^2)*η n)/2) atTop (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x:=(1-(2/π)^2))).mul hlim).sqrt.div_const 2
  filter_upwards [eventually_gt_atTop 0,signs,moments,ht.eventually_lt_const hδ] with n hn hs hm herr
  exact (agreement_fraction hn hs hm).trans_lt (add_lt_add_right herr _)

end Green84AlignedPairs
