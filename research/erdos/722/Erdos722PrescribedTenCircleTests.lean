import Erdos722AllOrNoExternalCircles
import Erdos722FifteenBlockRecognition

/-! At each prescribed pole a single nine-block test family works
with any of 48 additional circles. Enumerate the successful injections
into every binary target of even extension degree. -/
namespace Erdos722.OffPencil
open Finset Matrix OnePoint SublinePencils SublineEmbeddings TransversalGrids ErasedDirections
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem prescribed_ten_circle_tests {n : ℕ} (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
      Nat.card E=4 ∧ Nat.card F=4 ∧ (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ t : OnePoint K,let external := (design E).filter (fun A ↦ t∉A)
        external.card=48 ∧ ∃ U⊆poleBlocks E t,U.card=9 ∧ ∀ A∈external,
          (insert A U).card=10 ∧
          (∀ f : OnePoint K ↪ OnePoint L,(∀ B∈insert A U,B.map f∈design F) ↔ ∀ B∈design E,B.map f∈design F) ∧
          Nat.card {f : OnePoint K ↪ OnePoint L // ∀ B∈insert A U,B.map f∈design F}=
            (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,sf,de,df,law⟩ := fifteen_test_recognition even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ec : Fintype.card E=4 := by simpa only [Nat.card_eq_fintype_card] using se
  have ep : E≠⊤ := by
    intro eq
    have size := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [Nat.card_eq_fintype_card (α:=K),sk,←eq,se] at size
    contradiction
  obtain ⟨w,ind⟩ := outside_axis ep (one_ne_zero : (1:K)≠0)
  have ba := scalar_square_basis E (by rw [ec,sk]) 0 1 w one_ne_zero ind
  let b := HoleGeometry.reciprocalChart (0:K)
  have ne : (1 : GL (Fin 2) K) • (∞ : OnePoint K)≠b • ∞ := by simp [b]
  obtain ⟨T,subT,szT⟩ := choose_three_shared E sk se _ _ ne
  obtain ⟨U₀,V₀,_,_,_,_,_,_,equiv,count⟩ := law 1 b ne T subT szT
  have all := (Nat.card_congr (Equiv.subtypeEquivRight equiv)).symm.trans count
  refine ⟨E,F,se,sf,de,df,?_⟩
  intro t
  obtain ⟨g,gt⟩ := frame_to_infty t
  let a := g⁻¹
  have atPole : a • (∞ : OnePoint K)=t := by rw [←gt];exact inv_smul_smul g t
  have ord : Fintype.card (OnePoint K)=4^2+1 := Fintype.card_option.trans (congrArg (·+1) sk)
  have off := (quadratic_design_counts (q:=4) (by decide) ord (design E) de t).2.2
  refine ⟨off,gridAt E a 0 1 w,atPole ▸ chart_grid_in_pencil E a 0 1 w ba.1,?_,?_⟩
  · rw [moved_grid_size E a 0 1 w ba.1,ec]
  · intro A hA
    obtain ⟨ha,fin⟩ := mem_filter.mp hA
    have extA : a • ∞∉A := atPole ▸ fin
    have outside : A∉gridAt E a 0 1 w := fun h ↦ extA (mem_filter.mp (chart_grid_in_pencil E a 0 1 w ba.1 h)).2
    have test := ten_test_chart_iff E F ec a 0 1 w ba A ha extA
    refine ⟨?_,test,(Nat.card_congr (Equiv.subtypeEquivRight test)).trans all⟩
    rw [card_insert_of_notMem outside,moved_grid_size E a 0 1 w ba.1,ec]

end Erdos722.OffPencil

#print axioms Erdos722.OffPencil.prescribed_ten_circle_tests
