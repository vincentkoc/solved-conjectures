import Green39IntrinsicExpansionWidth
import Green39UnrestrictedIntervalExpansion

/-! # Strict separation between unrestricted and linear-budget interval expansions -/

open Finset Real Filter Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39IndependentSliceProbability Green39SliceExtensions Green39GapWindowScale
open scoped Classical Pointwise Topology

namespace Green39SparseExpansionSeparation

theorem subtraction {G : Type*} [Fintype G] (P Q : Finset G → Prop) (k : ℕ) :
    chance P k-chance Q k  ≤  chance (fun A => P A ∧ ¬Q A) k := by
  classical
  have eq : good (fun A => P A ∧ ¬Q A) k = good P k \ good Q k := by
    ext A
    rw [Finset.mem_sdiff]
    simp only [mem_good]
    tauto
  apply sub_le_iff_le_add.mpr
  unfold chance
  rw [eq,←add_div,←Nat.cast_add]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_le_card_sdiff_add_card) (Nat.cast_nonneg _)

noncomputable def ordinaryWidth (p : Prime) := ⌊(K p:ℝ)*log (K p)⌋₊

theorem upper_width (c : ℝ) : ∀ᶠ p : Prime in atTop,
    Green39PrimeDirectionTails.width 1 c p+K p  ≤  ordinaryWidth p := by
  have lg := Green39CouponWindowScale.log_top.comp sample_top
  have ll := tendsto_log_atTop.comp lg
  have up := (Green39ProgressionBudgetRegimes.growing 1 c).comp sample_top
  filter_upwards [ll.eventually_ge_atTop (c+1),up.eventually_ge_atTop (0:ℝ)] with p large nn
  let k := K p
  have hz : 0 ≤ Green39ProgressionBudgetRegimes.level 1 c k := nn
  have zero := mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) hz
  have flo := Nat.floor_le zero
  apply Nat.le_floor
  push_cast
  have l : c+1 ≤ log (log (k:ℝ)) := large
  have e : Green39ProgressionBudgetRegimes.level 1 c k+1 ≤ log k := by
    unfold Green39ProgressionBudgetRegimes.level
    linarith
  have times := mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) k)
  change ((⌊(k:ℝ)*Green39ProgressionBudgetRegimes.level 1 c k⌋₊:ℕ):ℝ)+(k:ℝ) ≤ (k:ℝ)*log k
  linarith only [flo,times]

noncomputable def probability (B : ℕ) (p : Prime) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (fun A : Finset (ZMod p.val) => Green39AllIntervalThickenings.wins (K p) (ordinaryWidth p) A ∧
    ¬Green39BudgetExpansionBarrier.wins (K p) (Green39MaskParameterBounds.width B (K p)) (B*K p) A) (K p)

theorem gap (B : ℕ) : Tendsto (probability B) atTop (𝓝 1) := by
  let wide := fun p => Green39PrimeDirectionTails.width 1 (log 8+1) p+K p
  let low := Green39UnrestrictedIntervalExpansion.probability wide
  let small := fun p => Green39IntrinsicExpansionWidth.probability p (Green39MaskParameterBounds.width B (K p)) (B*K p)
  have lo : Tendsto low atTop (𝓝 1) := Green39UnrestrictedIntervalExpansion.upper (by linarith : log 8<log 8+1)
  have sm : Tendsto small atTop (𝓝 0) := by
    apply Green39IntrinsicExpansionWidth.vanishing
    filter_upwards with p
    have eq : 1/(256*((B:ℝ)+1))=Green39MaskParameterBounds.a B/8 := by
      have nz : (B:ℝ)+1 ≠ 0 := by positivity
      dsimp [Green39MaskParameterBounds.a]
      field_simp
      <;> ring
    simp only [Green39MaskParameterBounds.width,eq,K,le_refl]
  have left := lo.sub sm
  rw [sub_zero] at left
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' left tendsto_const_nhds _ _
  · filter_upwards [upper_width (log 8+1)] with p w
    let _ : Fact p.val.Prime := ⟨p.property⟩
    let P := Green39AllIntervalThickenings.wins (p:=p.val) (K p) (ordinaryWidth p)
    let Q := Green39BudgetExpansionBarrier.wins (p:=p.val) (K p) (Green39MaskParameterBounds.width B (K p)) (B*K p)
    have cmp : low p  ≤  chance P (K p) := by
      apply Green39TypicalDifferenceSet.chance_mono
      rintro A ⟨d,nz,T,yes,thin⟩
      exact ⟨d,nz,T,yes,thin.trans w⟩
    exact (sub_le_sub_right cmp (small p)).trans (subtraction P Q (K p))
  · filter_upwards with p
    let _ : Fact p.val.Prime := ⟨p.property⟩
    let ok := fun A => Green39AllIntervalThickenings.wins (p:=p.val) (K p) (ordinaryWidth p) A ∧
      ¬Green39BudgetExpansionBarrier.wins (K p) (Green39MaskParameterBounds.width B (K p)) (B*K p) A
    have fit : K p ≤ Fintype.card (ZMod p.val) := by rw [ZMod.card];exact Nat.sqrt_le_self _
    have pair := Green39SharpAffineHoles.complement_chance fit ok
    have nn : 0 ≤ chance (fun A => ¬ok A) (K p) := by unfold chance;positivity
    change chance ok (K p) ≤ 1
    linarith only [pair,nn]

def dispersed {p : ℕ} [NeZero p] (k m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  (∃ T : Finset (ZMod p), T.card ≤ b ∧ A+T=univ) ∧ ¬Green39BudgetExpansionBarrier.wins k m b A

theorem counts {p k : ℕ} [NeZero p] (fit : k ≤ p) (m b : ℕ) :
    chance (dispersed (p:=p) k m b) k =
      (Green39.proportionCoverable p k b:ℝ)-chance (Green39BudgetExpansionBarrier.wins (p:=p) k m b) k := by
  let G := fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card ≤ b ∧ A+T=univ
  have sub : good (Green39BudgetExpansionBarrier.wins (p:=p) k m b) k ⊆ good G k := by
    intro A ha
    obtain ⟨hk,_,_,T,small,full,_⟩ := mem_good.mp ha
    exact mem_good.mpr ⟨hk,T,small,full⟩
  have eq : good (dispersed (p:=p) k m b) k = good G k \ good (Green39BudgetExpansionBarrier.wins k m b) k := by
    ext A
    rw [Finset.mem_sdiff]
    simp only [mem_good,dispersed,G]
    tauto
  rw [source_proportion fit]
  change chance (dispersed k m b) k=chance G k-chance (Green39BudgetExpansionBarrier.wins k m b) k
  simp only [chance,eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div]

noncomputable def dispersedChance (p : Prime) (m b : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (dispersed (p:=p.val) p.val.sqrt m b) p.val.sqrt

theorem original_iff (m : Prime → ℕ) (width : ∀ᶠ p : Prime in atTop,
    m p ≤ ⌈(1+1/(256*101:ℝ))*(p.val.sqrt:ℝ)*log p.val.sqrt⌉₊) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun p : Prime => dispersedChance p (m p) (100*p.val.sqrt)) atTop (𝓝 1) := by
  have localLimit := Green39IntrinsicExpansionWidth.vanishing 100 m (by norm_num at width ⊢;exact width)
  have id (p : Prime) : dispersedChance p (m p) (100*p.val.sqrt)=
      (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)-Green39IntrinsicExpansionWidth.probability p (m p) (100*p.val.sqrt) := by
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact counts (Nat.sqrt_le_self _) _ _
  constructor
  · intro h
    have v := h.sub localLimit
    rw [sub_zero] at v
    exact v.congr fun p => (id p).symm
  · intro h
    have v := h.add localLimit
    rw [add_zero] at v
    exact v.congr fun p => by rw [id,sub_add_cancel]

#print axioms counts
#print axioms original_iff
#print axioms subtraction
#print axioms upper_width
#print axioms gap

end Green39SparseExpansionSeparation
