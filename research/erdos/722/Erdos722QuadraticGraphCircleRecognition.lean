import Erdos722FieldFromOneQuadraticCircle
import Erdos722AllCharacteristicGraphCoordinates
import Erdos722SemiaffineCircleCovariance

/-! The selected lines determine the semiaffine chart. Its remaining
multiplicative freedom is tested by a single arbitrary off-pole circle. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil ScalarGraphTests
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem normalized_graph_circle (q : 2<Fintype.card E) (o v w : K) (basis : Function.Bijective (point E o v w))
    (a : E) (gen : ∀ x : E,x≠0 → ∃ n : ℕ,a^n=x) (u : OnePoint K ↪ OnePoint L) (hi : u ∞=∞)
    (test : ∀ B∈graphTests (fun i j ↦ point E o v w (i,j)) a,B.map u∈design F)
    (A : Finset (OnePoint K)) (ha : A∈design E) (off : ∞∉A) (accepted : A.map u∈design F) :
    ∀ B∈design E,B.map u∈design F := by
  obtain ⟨f,hf⟩ := affine_injection hi
  obtain ⟨σ,O,V,W,rep⟩ := QuadraticCircleRigidity.graph_coordinates E F q o v w basis.1 a gen u f hi hf test
  have size : Fintype.card K=Fintype.card E*Fintype.card E :=
    (Fintype.card_congr (Equiv.ofBijective _ basis)).symm.trans (Fintype.card_prod E E)
  obtain ⟨h,m,b,mn,val⟩ := field_from_one_circle E F size q σ u f hi hf
    (chart_covariance E F o v w O V W basis.2 f σ rep) A ha off accepted
  exact all_of_field_chart E F (Nat.card_congr σ.toEquiv) u hi h m b mn (fun x ↦ (hf x).trans (congrArg OnePoint.some (val x)))

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.normalized_graph_circle
