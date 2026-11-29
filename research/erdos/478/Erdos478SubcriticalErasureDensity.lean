import Erdos478CriticalErasureTransfer

/-! The width may depend on the prime and may be large on a set of relative
prime density zero. The same prime works for every allowed deletion in both halves. -/
namespace Erdos478.CriticalErasures
open Finset Real Filter Topology PrimeSpacing GapDensity HalfDeficitDensity
open scoped Classical
noncomputable section

def Subcritical (H : ℕ → ℕ) : Prop :=
  ∀ δ : ℝ, 0<δ → Tendsto (fun X => primeFraction X (fun p => δ*p<(H p:ℝ)*log p)) atTop (𝓝 0)

theorem subcritical_of_limit {H : ℕ → ℕ}
    (limit : Tendsto (fun p : ℕ => (H p:ℝ)*log p/p) atTop (𝓝 0)) : Subcritical H := by
  intro δ pos
  let R := fun p : ℕ => δ*p<(H p:ℝ)*log p
  obtain ⟨B,hB⟩ := eventually_atTop.mp (limit.eventually_lt_const pos)
  have absent (p : ℕ) (big : B<p) (pr : p.Prime) : ¬R p := by
    exact not_lt.mpr (le_of_lt ((div_lt_iff₀ (Nat.cast_pos.mpr pr.pos)).mp (hB p big.le)))
  let : DecidablePred R := fun p => Classical.propDecidable (R p)
  have cap (X : ℕ) : ((Nat.primesLE X).filter R).card≤B+1 := by
    rw [←card_range (B+1)]
    apply card_le_card
    intro p hp
    obtain ⟨prime,yes⟩ := mem_filter.mp hp
    exact mem_range.mpr (by by_contra! outside; exact absent p (by omega) (Nat.mem_primesLE.mp prime).2 yes)
  have small := (tendsto_const_nhds (x:=((B+1:ℕ):ℝ))).div_atTop
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  change Tendsto (fun X => primeFraction X R) _ _
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds small
  · intro X;unfold primeFraction;positivity
  · intro X;exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (cap X)) (Nat.cast_nonneg _)

theorem subcritical_density (pit : DegreeOnePrimeIdealTheorem) (H : ℕ → ℕ)
    (thin : Subcritical H) (b D : ℕ) :
    Tendsto (fun X => primeFraction X (fun p => survives b D p (H p))) atTop (𝓝 1) := by
  let P := fun p => ¬survives b D p (H p)
  have zero : Tendsto (fun X => primeFraction X P) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun X => ha.trans_le (by unfold primeFraction;positivity))
    · intro ε ep
      have pos : 0<ε/2 := by positivity
      obtain ⟨δ,dp,_,cut⟩ := critical_width_quantile pit b D pos
      let Q := fun p => ¬survives b D p (width δ p)
      let R := fun p : ℕ => δ*p<(H p:ℝ)*log p
      have cover (p : ℕ) (pr : p.Prime) (bad : P p) : Q p ∨ R p := by
        by_cases h : H p≤width δ p
        · exact Or.inl (fun good => bad (survives_mono h good))
        · right
          by_contra no
          apply h
          apply Nat.le_floor
          exact (le_div_iff₀ (log_pos (Nat.one_lt_cast.mpr pr.one_lt))).mpr (le_of_not_gt no)
      filter_upwards [cut,(thin δ dp).eventually_lt_const pos] with X first second
      let : DecidablePred P := fun p => Classical.propDecidable (P p)
      let : DecidablePred Q := fun p => Classical.propDecidable (Q p)
      let : DecidablePred R := fun p => Classical.propDecidable (R p)
      have coverCount : ((Nat.primesLE X).filter P).card ≤
          ((Nat.primesLE X).filter Q).card + ((Nat.primesLE X).filter R).card := by
        apply (card_le_card ?_).trans (card_union_le ((Nat.primesLE X).filter Q) ((Nat.primesLE X).filter R))
        intro p hp
        obtain ⟨hx,bad⟩ := mem_filter.mp hp
        rcases cover p (Nat.mem_primesLE.mp hx).2 bad with q|r
        · exact mem_union_left _ (mem_filter.mpr ⟨hx,q⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hx,r⟩)
      have c : primeFraction X P ≤ primeFraction X Q+primeFraction X R := by
        unfold primeFraction
        rw [←add_div,←Nat.cast_add]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr coverCount) (Nat.cast_nonneg _)
      change primeFraction X Q<ε/2 at first
      change primeFraction X R<ε/2 at second
      linarith only [c,first,second]
  have one := (tendsto_const_nhds (x:=(1:ℝ))).sub zero
  rw [sub_zero] at one
  exact one.congr' ((fraction_complement (fun p => survives b D p (H p))).mono fun _ eq => by
    dsimp [P];linarith)

#print axioms subcritical_of_limit
#print axioms subcritical_density
end
end Erdos478.CriticalErasures
