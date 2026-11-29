import Green53DualMedianShifts
import Green53MedianAntipodalHoles

/-! # A positive erasure tolerance away from the antipodal caps -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Filter Topology Green53Threshold Green53WalshSyndromeCounts Green53SparseFrameReadings Green53DirectionalPairs
open Green53AlignedBallPatterns (outside)
open scoped Classical Pointwise
variable (I:Type*) [Fintype I] [DecidableEq I]

theorem cap_test {v:ℝ} (hv:v<1) : ∃ η:ℝ,0<η ∧ ∃ d N:ℕ,∀ n≥N,
    ∀ b:I→V (Fin n)≃ₗ[F]V (Fin n),frameRelations b d → ∀ (c:I→V (Fin n)) (T:Finset (V (Fin n))),
    (T.card:ℝ)/(2:ℝ)^n≤η → ∀ y:V (Fin n),
    y∉(outside b c (n/2) \ T)+(outside b c (n/2) \ T) → ∃ i,v<flippedRate b y i := by
  let q := directionFactor v ^ Fintype.card I
  have pos : 0<q := pow_pos (factor_positive hv) _
  obtain ⟨d,N,unif⟩ := profile_test I (show 0<q/2 by positivity)
  refine ⟨q/4,by positivity,d,N,?_⟩
  intro n nN b free c T small y miss
  by_contra! contrary
  have low : q≤∏ i,directionFactor (flippedRate b y i) := by
    unfold q
    rw [←card_univ (α:=I),←prod_const (s:=(univ:Finset I))]
    exact prod_le_prod (fun _ _=>(factor_positive hv).le) (fun i _=>factor_antitone (contrary i))
  have err := (abs_lt.mp (unif n nN b free c y)).1
  have erased := erase_bound b c y T miss
  linarith

end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.cap_test
