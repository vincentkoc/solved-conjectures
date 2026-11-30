import Green39FullDirectionSpan

/-! # Green 39 after excluding every short arithmetic-progression witness -/

open Finset Filter Real Green39PrimeAffineThreshold Green39IndependentSliceProbability
open Green39SliceExtensions Green39MaskSamplingInequality Green39FullDirectionSpan
open scoped Classical Pointwise Topology

namespace Green39AdaptiveProgressionSpan

def dispersed {p : ℕ} [NeZero p] (m b : ℕ) (A : Finset (ZMod p)) : Prop :=
  (∃ T : Finset (ZMod p), T.card ≤ b ∧ A+T=univ) ∧ ¬anyArc m b A

theorem counts {p k : ℕ} [NeZero p] (fit : k ≤ p) (m b : ℕ) :
    chance (dispersed (p:=p) m b) k =
      (Green39.proportionCoverable p k b:ℝ)-chance (anyArc (p:=p) m b) k := by
  let G := fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card ≤ b ∧ A+T=univ
  have sub : good (anyArc (p:=p) m b) k ⊆ good G k := by
    intro A ha
    obtain ⟨hk,_,_,T,_,_,small,full⟩ := mem_good.mp ha
    exact mem_good.mpr ⟨hk,T,small,full⟩
  have eq : good (dispersed (p:=p) m b) k = good G k \ good (anyArc m b) k := by
    ext A
    rw [Finset.mem_sdiff]
    simp only [mem_good,dispersed,G]
    tauto
  rw [source_proportion fit]
  change chance (dispersed m b) k=chance G k-chance (anyArc m b) k
  simp only [chance,eq,card_sdiff_of_subset sub,Nat.cast_sub (card_le_card sub),sub_div]

noncomputable def dispersedChance (p : Prime) (m b : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (dispersed (p:=p.val) m b) p.val.sqrt

theorem original_iff (m : Prime → ℕ) (width : ∀ᶠ p : Prime in atTop,
    m p ≤ ⌈(1+1/(256*101:ℝ))*(p.val.sqrt:ℝ)*log p.val.sqrt⌉₊) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)) atTop (𝓝 1) ↔
      Tendsto (fun p : Prime => dispersedChance p (m p) (100*p.val.sqrt)) atTop (𝓝 1) := by
  have localLimit := vanishing m 100 (by norm_num at width ⊢;exact width)
  have id (p : Prime) : dispersedChance p (m p) (100*p.val.sqrt)=
      (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)-arcChance p (m p) (100*p.val.sqrt) := by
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

end Green39AdaptiveProgressionSpan
