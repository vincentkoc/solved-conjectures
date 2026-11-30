import Green32DirectionMenuLaw
import Green32SquareRootDilates

/-! # The largest empty gap across every dilate of a random square-root-sized set -/

namespace Green32LargeGapFrequency

open Finset Filter Real Green32LogMenuScale Green32DilateMaxGapCertificate Green32SquareRootDilates
open scoped Classical Pointwise

noncomputable def allDirections (p : ℕ) [Fact p.Prime] : Finset (ZMod p) := univ.erase 0

noncomputable def frequency (p L : ℕ) [Fact p.Prime] : ℝ :=
  ((((univ : Finset (ZMod p)).powersetCard ⌊sqrt (p:ℝ)⌋₊).filter (fun A =>
    ∃ c : (ZMod p)ˣ, Green32.HasGap (c • A) L)).card:ℝ)/p.choose ⌊sqrt (p:ℝ)⌋₊

theorem all_nonempty (p : ℕ) [Fact p.Prime] : (allDirections p).Nonempty :=
  ⟨1,mem_erase.mpr ⟨one_ne_zero,mem_univ _⟩⟩

theorem identify (p L : ℕ) [Fact p.Prime] : frequency p L=chance (allDirections p) L p.sqrt := by
  unfold frequency chance successes
  rw [nat_floor_real_sqrt_eq_nat_sqrt]
  congr 2
  apply congrArg Finset.card
  apply filter_congr;intro A _
  constructor
  · rintro ⟨c,h⟩
    exact ⟨↑c⁻¹,mem_erase.mpr ⟨Units.ne_zero _,mem_univ _⟩,(Green32DilateGapArcs.gap_iff A c L).mp h⟩
  · rintro ⟨d,hd,h⟩
    let v := Units.mk0 d (mem_erase.mp hd).1
    refine ⟨v⁻¹,(Green32DilateGapArcs.gap_iff A v⁻¹ L).mpr ?_⟩
    simpa [v] using h

theorem all_window (c : ℝ) (p : ℕ) [Fact p.Prime] :
    window c p (allDirections p).card=⌊c*scale p⌋₊ := by
  have sz : (allDirections p).card=p-1 := by simp [allDirections]
  rw [sz];simp [window,scale,mul_assoc]

theorem below {b ε : ℝ} (bp : 0<b) (lim : b<3/2) (ep : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,letI : Fact p.Prime := ⟨hp⟩
      1-ε ≤ frequency p ⌊b*unitLength p⌋₊ := by
  let c := (1+b/(3/2))/2
  have cp : 0<c := by dsimp [c];positivity
  have c1 : c<1 := by dsimp [c];linarith
  have cut : b/c<3/2 := (div_lt_iff₀ cp).mpr (by dsimp [c];linarith)
  filter_upwards [ratio.eventually (Ioi_mem_nhds cut),Green32DirectionMenuLaw.below cp c1 ep,
    eventually_gt_atTop (1:ℕ)] with p norm low pp
  intro hp;let _ : Fact p.Prime := ⟨hp⟩
  let I := allDirections p
  have hh := low hp I (all_nonempty p) (notMem_erase _ _)
  rw [all_window] at hh
  have width : b*unitLength p ≤ c*scale p := by
    have h := (div_lt_div_iff₀ cp (unit_pos pp)).mp norm
    linarith only [h]
  rw [identify];exact hh.trans (Green32ArcEntranceCounting.monotone_length _ (Nat.floor_le_floor width) _)

theorem above {b ε : ℝ} (lim : 3/2<b) (ep : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,letI : Fact p.Prime := ⟨hp⟩
      frequency p ⌊b*unitLength p⌋₊ ≤ ε := by
  let c := (1+b/(3/2))/2
  have c1 : 1<c := by dsimp [c];linarith
  have cp : 0<c := by linarith
  have cut : 3/2<b/c := (lt_div_iff₀ cp).mpr (by dsimp [c];linarith)
  filter_upwards [ratio.eventually_lt_const cut,Green32DirectionMenuLaw.above c1 ep,
    eventually_gt_atTop (1:ℕ)] with p norm high pp
  intro hp;let _ : Fact p.Prime := ⟨hp⟩
  let I := allDirections p
  have hh := high hp I (all_nonempty p) (notMem_erase _ _)
  rw [all_window] at hh
  have width : c*scale p ≤ b*unitLength p := by
    have h := (div_lt_div_iff₀ (unit_pos pp) cp).mp norm
    linarith only [h]
  rw [identify];exact (Green32ArcEntranceCounting.monotone_length _ (Nat.floor_le_floor width) _).trans hh

theorem canonical {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ p : ℕ in atTop,∀ hp : p.Prime,letI : Fact p.Prime := ⟨hp⟩
      1-ε ≤ frequency p ⌊100*(p:ℝ)/sqrt p⌋₊ := by
  have logs : Tendsto (fun p : ℕ => log (p:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [below (b := 1) (by norm_num) (by norm_num) ep,logs.eventually_ge_atTop 100] with p base lg
  intro hp;let _ : Fact p.Prime := ⟨hp⟩
  have sp : 0 < sqrt (p:ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.pos)
  have w : 100*(p:ℝ)/sqrt p ≤ 1*unitLength p := by
    calc 100*(p:ℝ)/sqrt p = 100*sqrt (p:ℝ) := by
           apply (div_eq_iff sp.ne').mpr;linear_combination -100*(Real.sq_sqrt (Nat.cast_nonneg p))
         _ ≤ _ := by unfold unitLength;nlinarith only [mul_le_mul_of_nonneg_right lg sp.le]
  have h := base hp
  rw [identify] at h ⊢
  exact h.trans (Green32ArcEntranceCounting.monotone_length _ (Nat.floor_le_floor w) _)

end Green32LargeGapFrequency

#print axioms Green32LargeGapFrequency.below
#print axioms Green32LargeGapFrequency.above
#print axioms Green32LargeGapFrequency.canonical
