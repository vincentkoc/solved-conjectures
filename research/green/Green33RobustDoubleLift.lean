import Green33RobustCyclicLift

/-! A strict quotient basis lifts at exactly two points per occupied label. -/
open Finset Green33LayerSlides Green33RobustLayers Green33RobustLifts Green33StrictReduction Filter
open scoped Pointwise Topology
namespace Green33RobustKernel

/-- In a cyclic extension with kernel of order three the same two kernel
coordinates at each occupied label give a strict basis after every
independent shift. No coprimality is needed. -/
theorem double_lift {m : ℕ+} (A : Finset (ZMod m)) (cover : StrictCover A) :
    ∃ T : Finset (ZMod (m*(3 : ℕ+)).val), T.card = 2*A.card ∧
      ∀ h, StrictCover (displaced (projection m 3) T h) := by
  classical
  let π := projection m 3
  let e := kernelEquiv m 3
  let D : Finset (ZMod (3 : ℕ+)) := {0,1}
  let B (i : ZMod m) : Finset π.ker := if i ∈ A then D.image e else ∅
  let T := assemble π _ (section_right m 3) B
  have card : D.card=2 := by decide
  have full : D+D=univ := by decide
  have twice : D.image e+D.image e=univ := by
    rw [←image_add,full,image_univ_of_surjective e.surjective]
  refine ⟨T,?_,?_⟩
  · refine (piece_total π _ (section_right m 3) T).symm.trans ?_
    simp only [T,piece_assemble,B,apply_ite Finset.card,card_image_of_injective _ e.injective,card,card_empty]
    simp [sum_ite_mem,Nat.mul_comm]
  · apply strict_of_pairs
    intro x
    obtain ⟨i,hi,j,hj,ne,eq⟩ := cover x
    exact ⟨i,j,ne,eq,by simpa only [B,if_pos hi,if_pos hj] using twice⟩
#print axioms double_lift

/-- Exact strict robustness at the order-three coefficient, conditional
on the original Green 33 predicate. The quotient normalization is
2√2, equivalent to √(8/3) in the ambient cyclic group. -/
theorem kernel_three_of_green (green : OrdinaryLimit) :
    ∃ m : ℕ → ℕ+, Tendsto (fun i => (m i).val) atTop atTop ∧
      ∃ T : ∀ i, Finset (ZMod (m i*(3 : ℕ+)).val),
        Tendsto (fun i => ((T i).card : ℝ)/Real.sqrt (m i)) atTop (𝓝 (2*Real.sqrt 2)) ∧
        ∀ i h, StrictCover (displaced (projection (m i) 3) (T i) h) := by
  let δ (i : ℕ) : ℝ := 1/((i : ℝ)+1)
  have pick (i : ℕ) : ∃ m : ℕ+, i ≤ m.val ∧ ∃ A : Finset (ZMod m),
      StrictCover A ∧ |(A.card : ℝ)/Real.sqrt m-Real.sqrt 2| < δ i := by
    obtain ⟨m,large,A,strict,near⟩ := frequently_atTop.mp
      (ordinary_iff_strict.mp green (δ i) (by dsimp [δ]; positivity)) (Nat.succPNat i)
    exact ⟨m,(Nat.le_succ _).trans large,A,strict,near⟩
  choose m large A strict near using pick
  choose T card robust using fun i => double_lift (A i) (strict i)
  refine ⟨m,tendsto_atTop_mono large tendsto_id,T,?_,robust⟩
  have size : Tendsto (fun i => ((A i).card : ℝ)/Real.sqrt (m i)) atTop (𝓝 (Real.sqrt 2)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Real.dist_eq] using squeeze_zero (fun i => abs_nonneg _)
      (fun i => (near i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [card,Nat.cast_mul,Nat.cast_ofNat,mul_div_assoc] using size.const_mul 2
#print axioms kernel_three_of_green
end Green33RobustKernel
