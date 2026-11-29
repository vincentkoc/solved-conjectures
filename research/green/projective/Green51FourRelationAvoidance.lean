import Green51FourRelationTargets
import Green51SubdivisionDensity

/-! # Avoiding direction sets with at most four independent relations -/

namespace Green51FourCuts
open Finset Green51AffineRows Green51DirectionColumns Green51GirthFrame Green53ParityThreshold
open Green51ProjectiveWords Green51RetractionBoundary
open scoped Classical Pointwise
variable {G:Type*} [AddCommGroup G] [Module F G] [DecidableEq G] [Fintype G]

theorem avoiding_lower {D C:Finset G} (c:ShortestOddCircuit D C) (budget:D.card≤Green51Nullity.rank D+4) :
    ∃ m:ℕ,C.card≤2*m+1+2*((C.card/3+2)/3) ∧ ∃ A:Finset G,(∀ d∈D,d∉A+A) ∧
      Fintype.card G*2^(2*m)≤2*A.card*2^(2*m)+Fintype.card G*(2*m).choose m := by
  classical
  obtain ⟨k,ko,lower,cut,one⟩ := direction_cuts c budget
  let m := k/2
  have kw : 2*m+1=k := by dsimp [m];omega
  let e := finCongr kw
  let L : G →ₗ[F] Green51CircuitBall.Cube m := LinearMap.pi (fun i => cut (e i.castSucc))
  have omitted (d:G) (hd:d∈D) : L d∉Green51Hyperplane.ball m 0+Green51Hyperplane.ball m 0 := by
    apply Green51OddSubdivision.projected_omissions (fun i => cut (e i) d)
    obtain ⟨j,hj,uniq⟩ := one d hd
    have point : univ.filter (fun i => cut (e i) d=0)={e.symm j} := by
      ext i
      simp only [mem_filter,mem_univ,true_and,mem_singleton]
      exact ⟨fun h => e.injective ((uniq _ h).trans (e.apply_symm_apply j).symm),
        fun h => by rw [h,e.apply_symm_apply];exact hj⟩
    rw [point,card_singleton]
  obtain ⟨A,avoid,large⟩ := Green51DirectionDensity.pullback D (Green51Hyperplane.ball m 0) L omitted
  have model : 2*(Green51Hyperplane.ball m 0).card+(2*m).choose m=2^(2*m) := by
    simpa using (Green51Hyperplane.hamming_ball_data m 0).1
  simp only [Fintype.card_fun,Fintype.card_fin,F,ZMod.card,Nat.add_zero] at large
  refine ⟨m,by omega,A,avoid,?_⟩
  nlinarith only [large,congrArg (fun n => Fintype.card G*n) model]
end Green51FourCuts

#print axioms Green51FourCuts.avoiding_lower
