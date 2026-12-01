import Erdos722AllCharacteristicCircleCharts
import Erdos722ThreeCommonDirections
import Erdos722FieldCircleCensus

/-! In every quadratic subline plane of scalar order at least three, the tests through the
prescribed pole are chosen before the off-pole circle, the target
scalar field, and the injection. -/
universe v
namespace Erdos722.QuadraticCircleRigidity
open ScalarGraphTests Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections OffPencil
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem prescribed_circle_tests (E : Subfield K) [Fintype E] (q : ℕ)
    (order : Fintype.card E=q) (large : 2<q) (square : Fintype.card K=q^2) (t : OnePoint K) :
    (design E).IsBlockDesign 3 (q+1) ∧ (design E).card=q*(q^2+1) ∧
    ((design E).filter (fun A ↦ t∉A)).card=q^2*(q-1) ∧
    ∃ U⊆poleBlocks E t,U.card=2*q+3 ∧
    (∀ u : Equiv.Perm (OnePoint K),(∀ B∈U,B.map u.toEmbedding∈design E) ↔ sendsPencil E u t) ∧
    (∀ {L : Type v} [Field L] [DecidableEq L] [Fintype L] (F : Subfield L) [Fintype F]
      (u : OnePoint K ↪ OnePoint L),(∀ B∈U,B.map u∈design F) ↔ mapsPencil E F u t) ∧ ∀ A∈(design E).filter (fun A ↦ t∉A),
      (insert A U).card=2*q+4 ∧
      (∀ u : Equiv.Perm (OnePoint K),(∀ B∈insert A U,B.map u.toEmbedding∈design E) ↔ ∀ B∈design E,B.map u.toEmbedding∈design E) ∧
      ∀ {L : Type v} [Field L] [DecidableEq L] [Fintype L] (F : Subfield L) [Fintype F],
        (∀ u : OnePoint K ↪ OnePoint L,(∀ B∈insert A U,B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F) ∧
        ∀ (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] [CharP L l] {d n : ℕ},
          Fintype.card K=p^d → Fintype.card L=l^n →
          Nat.card {u : OnePoint K ↪ OnePoint L // ∀ B∈insert A U,B.map u∈design F}=
            if Nat.card F=q ∧ p=l ∧ d∣n then (l^n+1)*l^n*(l^n-1)*d else 0 := by
  have de := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  rw [order] at de
  have pts : Fintype.card (OnePoint K)=q^2+1 := Fintype.card_option.trans (congrArg (·+1) square)
  have counts := quadratic_design_counts (by omega : 2≤q) pts _ de t
  have many : 2<Fintype.card E := order ▸ large
  have ep : E≠⊤ := by
    intro eq
    have h := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [←eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,order,square] at h
    nlinarith
  obtain ⟨w,ind⟩ := outside_axis ep (one_ne_zero : (1:K)≠0)
  have ba := scalar_square_basis E (by rw [order,square,pow_two]) 0 1 w one_ne_zero ind
  obtain ⟨a,az,gen⟩ := primitive_scalar (S:=E)
  obtain ⟨c,cz,co⟩ := third_of_card (V:=E) many 0 1
  have ao : a≠1 := by
    intro eq
    obtain ⟨n,hn⟩ := gen c cz
    exact co (by simpa [eq] using hn.symm)
  obtain ⟨b,bt⟩ := frame_to_infty t
  let g := b⁻¹
  have pole : g • (∞ : OnePoint K)=t := by rw [←bt];exact inv_smul_smul b t
  let U := graphAt E g 0 1 w a
  have sub : U⊆poleBlocks E t := pole ▸ graph_at_pencil E g 0 1 w ba.1 a
  have size : U.card=2*q+3 := (graph_at_count E g 0 1 w ba.1 a az ao).trans (by rw [order])
  refine ⟨de,counts.1,counts.2.2,U,sub,size,?_,?_,?_⟩
  · intro u
    exact pole ▸ quadratic_pencil_iff E E many g 0 1 w ba a gen u.toEmbedding
  · intro L _ _ _ F _ u
    exact pole ▸ quadratic_pencil_iff E F many g 0 1 w ba a gen u
  intro A hA
  obtain ⟨ha,off⟩ := mem_filter.mp hA
  have absent : A∉U := fun h ↦ off (mem_filter.mp (sub h)).2
  refine ⟨by rw [card_insert_of_notMem absent,size],fun u ↦ quadratic_chart_iff E E many g 0 1 w ba a gen A ha (pole ▸ off) u.toEmbedding,?_⟩
  intro L _ _ _ F _
  have eq := quadratic_chart_iff E F many g 0 1 w ba a gen A ha (pole ▸ off)
  refine ⟨eq,?_⟩
  intro p l _ _ _ _ d n sk sl
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq),field_circle_count E F ep many p l sk sl]
  simp only [Nat.card_eq_fintype_card,order,eq_comm (a:=q)]

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.prescribed_circle_tests
