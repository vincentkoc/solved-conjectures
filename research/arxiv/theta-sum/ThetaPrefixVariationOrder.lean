import ThetaPrimeSubtractiveCount
import ThetaAbsoluteHardyRows
import ThetaRowVariationLower

/-! Uniform logarithmic-square bounds for the actual rowwise ECF remainders, in both directions. -/
noncomputable section
open Filter Topology Finset Real
namespace Arxiv.«2501.03234».ThetaPrefixVariationOrder
open ThetaSubtractivePrefixCost ThetaSubtractiveStates ThetaPrimeSubtractiveCount
open ThetaSignedRowRemainder ThetaAbsoluteHardyRows ThetaRowVariationLower ThetaEvenRowTransfer

def scale (p : ℕ) : ℝ := (1+log p)^2
def approx (p : ℕ) (fuel : ℕ → ℕ) (h : ℕ) : ℝ := ecf (fuel h) h p
def remainder (p s : ℕ) (fuel : ℕ → ℕ) := variation p s (approx p fuel)

lemma scale_one {p : ℕ} (hp : 0 < p) : 1 ≤ scale p := by
  have h := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hp)
  unfold scale
  nlinarith only [h,sq_nonneg (log (p : ℝ))]

lemma harmonic_le {p n : ℕ} (hp : 0 < p) (hn : n ≤ p) :
    (harmonic n : ℝ)^2 ≤ scale p := by
  by_cases h₀ : n=0
  · subst n; simpa [scale] using sq_nonneg (1+log (p : ℝ))
  have hpos := (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h₀) : (0 : ℝ) < n)
  have h := harmonic_le_one_add_log n
  have hh := Real.log_le_log hpos (Nat.cast_le.mpr hn)
  have h₀ : 0 ≤ (harmonic n : ℝ) := (Real.log_nonneg (show (1 : ℝ) ≤ (n+1 : ℕ) by exact_mod_cast (show 1 ≤ n+1 by omega))).trans (log_add_one_le_harmonic n)
  exact pow_le_pow_left₀ h₀ (h.trans (add_le_add_right hh 1)) 2

theorem all_depths {p : ℕ} [Fact p.Prime] (ho : p%2=1) (fuel : ℕ → ℕ) :
    ∑ h ∈ evenRows p, |approx p fuel h| ≤ 9*p*scale p := by
  have hp := (Fact.out : p.Prime)
  have h₁ (h : ℕ) (hh : h ∈ evenRows p) : |approx p fuel h| ≤ (height h p : ℝ) := by
    obtain ⟨hm,he⟩ := mem_filter.mp hh
    have hpar := Nat.even_iff.mp he
    have hl := (mem_Ico.mp hm).2
    unfold approx
    exact_mod_cast height_bound (fuel h) h p hl (by omega)
  have h₂ : (evenRows p) ⊆ Ico 1 p := filter_subset _ _
  have ht : ((∑ h ∈ Ico 1 p, height h p : ℕ) : ℝ) ≤ p+(states p).card := by exact_mod_cast total p
  have hs := cardinal hp
  have hh := harmonic_le hp.pos (Nat.sqrt_le_self p)
  have hscale := scale_one hp.pos
  calc
    _ ≤ ∑ h ∈ evenRows p, (height h p : ℝ) := sum_le_sum h₁
    _ ≤ ∑ h ∈ Ico 1 p, (height h p : ℝ) := sum_le_sum_of_subset_of_nonneg h₂ (fun _ _ _ => by positivity)
    _ ≤ (p : ℝ)+(states p).card := by simpa only [Nat.cast_sum] using ht
    _ ≤ _ := by nlinarith only [hs,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p),
      mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) p)]

theorem upper {p : ℕ} [Fact p.Prime] (hp : p%2=1) (s : ℕ) (fuel : ℕ → ℕ) :
    remainder p s fuel ≤ 14*p*scale p := by
  have hpos := (Fact.out : p.Prime).pos
  have h := terminal hp
  have hh := harmonic_le hpos (Nat.div_le_self p 2)
  have h₁ := all_depths hp fuel
  have hmass : (∑ h ∈ evenRows p, excess p s (approx p fuel) h) ≤
      (∑ h ∈ evenRows p, |approx p fuel h|)+(∑ h ∈ evenRows p, |(S' h p : ℝ)|) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro h _
    unfold excess
    apply max_le _ (add_nonneg (abs_nonneg _) (abs_nonneg _))
    split_ifs <;> linarith only [le_abs_self (approx p fuel h),neg_abs_le (approx p fuel h),
      le_abs_self (S' h p : ℝ),neg_abs_le (S' h p : ℝ)]
  exact hmass.trans (by nlinarith only [h,h₁,
    mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) p),
    mul_le_mul_of_nonneg_left (scale_one hpos) (Nat.cast_nonneg (α := ℝ) p)])

theorem both_sides : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
    ∀ s ≤ 1, ∀ fuel : ℕ → ℕ, (∀ h ∈ evenRows p, fuel h*fuel h ≤ p) →
      (p : ℝ)*scale p/49152 ≤ remainder p s fuel ∧ remainder p s fuel ≤ 14*p*scale p := by
  have hl : Tendsto (fun p : ℕ => log p) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [original_rows,hl.eventually_ge_atTop 1] with p hh hlog hprime ho s hs fuel hF
  let : Fact p.Prime := ⟨hprime⟩
  refine ⟨?_,upper (Nat.odd_iff.mp ho) s fuel⟩
  have h' := hh hprime ho s hs p.sqrt (Nat.sqrt_le _) (approx p fuel) (by
    intro h hm
    have he := depth_bound (fuel h) h p
    have he' := Nat.le_sqrt.mpr (hF h hm)
    unfold approx
    exact (show |((ecf (fuel h) h p : ℤ) : ℝ)| ≤ fuel h by exact_mod_cast he).trans (Nat.cast_le.mpr he'))
  have hscale : scale p ≤ 4*(log p)^2 := by
    unfold scale
    nlinarith only [hlog,mul_nonneg (show 0 ≤ log p-1 by linarith) (show 0 ≤ log p+1 by linarith)]
  apply le_trans _ h'
  nlinarith only [mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg (α := ℝ) p)]

#print axioms all_depths
#print axioms upper
#print axioms both_sides
end Arxiv.«2501.03234».ThetaPrefixVariationOrder
