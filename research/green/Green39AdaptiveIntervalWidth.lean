import Green39LocalWidthReadback

/-! # Green's translate budget after excluding localized witnesses -/

open Finset Filter Real Green39ContainedSampleRooting Green39LocalizedCoverTransport
open Green39IndependentSliceProbability Green39SliceExtensions Green39PrimeAffineThreshold
open scoped Classical Topology Pointwise

namespace Green39AdaptiveIntervalWidth

def remoteOnly {p : ℕ} [NeZero p] (m B : ℕ) (A : Finset (ZMod p)) : Prop :=
  (∃ T : Finset (ZMod p), T.card ≤ B ∧ A+T=univ) ∧ ¬movable m B A

theorem split {p k : ℕ} [NeZero p] (fit : k ≤ p) (m B : ℕ) :
    (Green39.proportionCoverable p k B:ℝ) =
      chance (remoteOnly (p:=p) m B) k + chance (movable (p:=p) m B) k := by
  classical
  let E := fun A : Finset (ZMod p) => ∃ T : Finset (ZMod p), T.card ≤ B ∧ A+T=univ
  have sub (A : Finset (ZMod p)) : movable m B A → E A := by
    rintro ⟨_,T,_,card,full⟩
    exact ⟨T,card,full⟩
  have partition : good E k = good (remoteOnly m B) k ∪ good (movable m B) k := by
    ext A
    simp only [mem_good,mem_union,remoteOnly]
    change _ ∧ E A ↔ (_ ∧ E A ∧ ¬movable m B A) ∨ (_ ∧ movable m B A)
    constructor
    · rintro ⟨hk,ok⟩
      by_cases loc : movable m B A
      · exact Or.inr ⟨hk,loc⟩
      · exact Or.inl ⟨hk,ok,loc⟩
    · rintro (⟨hk,ok,_⟩|⟨hk,loc⟩)
      · exact ⟨hk,ok⟩
      · exact ⟨hk,sub A loc⟩
  have dis : Disjoint (good (remoteOnly (p:=p) m B) k) (good (movable m B) k) := by
    apply disjoint_left.mpr
    intro A h q
    exact (mem_good.mp h).2.2 (mem_good.mp q).2
  rw [source_proportion fit]
  change chance E k = _
  simp only [chance,partition,card_union_of_disjoint dis,Nat.cast_add,add_div]

noncomputable def localChance (m : Prime → ℕ) (B : ℕ) (p : Prime) : ℝ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  chance (movable (p:=p.val) (m p) (B*p.val.sqrt)) p.val.sqrt

noncomputable def remoteChance (m : Prime → ℕ) (B : ℕ) (p : Prime) : ℝ :=
  letI : NeZero p.val := ⟨p.property.ne_zero⟩
  chance (remoteOnly (p:=p.val) (m p) (B*p.val.sqrt)) p.val.sqrt

theorem local_limit (m : Prime → ℕ) (B : ℕ)
    (deficit : Tendsto (fun p : Prime => (m p:ℝ)/p.val.sqrt-log p.val.sqrt-log (log p.val.sqrt)) atTop atBot) :
    Tendsto (localChance m B) atTop (𝓝 0) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro x seq
  let : ∀ u, NeZero (x u).val := fun u => ⟨(x u).property.ne_zero⟩
  exact Green39IntervalReserveScale.vanishing (fun u => (x u).val) (m ∘ x)
    (prime_order_top.comp seq) B (deficit.comp seq)

/-- The unrestricted event is asymptotically unchanged when only samples with
no interval-supported witness of the same budget are counted. -/
theorem original_iff (m : Prime → ℕ)
    (deficit : Tendsto (fun p : Prime => (m p:ℝ)/p.val.sqrt-log p.val.sqrt-log (log p.val.sqrt)) atTop atBot) :
    Tendsto (fun p : Prime => (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ)) atTop (𝓝 1) ↔
      Tendsto (remoteChance m 100) atTop (𝓝 1) := by
  have v := local_limit m 100 deficit
  have id (p : Prime) : (Green39.proportionCoverable p.val p.val.sqrt (100*p.val.sqrt):ℝ) =
      remoteChance m 100 p+localChance m 100 p := by
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    exact split (Nat.sqrt_le_self _) _ _
  constructor
  · intro h
    have diff := h.sub v
    rw [sub_zero] at diff
    apply diff.congr
    intro p
    simp only [id,add_sub_cancel_right]
  · intro h
    have sum := h.add v
    rw [add_zero] at sum
    exact sum.congr fun p => (id p).symm

#print axioms split
#print axioms local_limit
#print axioms original_iff

end Green39AdaptiveIntervalWidth
