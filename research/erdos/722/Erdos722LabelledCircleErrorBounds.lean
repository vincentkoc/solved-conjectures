import Erdos722UniformCircleDistance
import Erdos722FinQuadraticCircleRecognition

/-! Transport exact failure counts through independent point labels. -/
namespace Erdos722.CircleTestDistance
open Finset OnePoint SublinePencils
open scoped Classical
variable {K L V W : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [Fintype V] [Fintype W] (E : Subfield K) [Fintype E] (F : Subfield L) [Fintype F]

theorem label_design (l : V ≃ OnePoint K) :
    (design E).map l.finsetCongr.symm.toEmbedding=Sublines.blocks E.subtype l := by
  classical
  ext B
  rw [mem_map_equiv,labelled_block_iff E l B]
  rfl

omit [Fintype V] [Field K] [DecidableEq K] [Fintype K] in
theorem labelled_failures (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) (T : Finset (Finset (OnePoint K))) :
    ((T.map l.finsetCongr.symm.toEmbedding).filter (fun B ↦ B.map u∉Sublines.blocks F.subtype m)).card=
    (T.filter (fun C ↦ C.map ((l.symm.toEmbedding.trans u).trans m.toEmbedding)∉design F)).card := by
  classical
  let h := (l.symm.toEmbedding.trans u).trans m.toEmbedding
  have square (B : Finset V) : (B.map u).map m.toEmbedding=(B.map l.toEmbedding).map h := by
    rw [Finset.map_map,Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun x ↦ by simp [h]
  rw [←card_map (f:=l.finsetCongr.symm.toEmbedding) (s:=T.filter (fun C ↦ C.map h∉design F))]
  apply congrArg card
  ext B
  simp only [mem_filter,mem_map_equiv,Equiv.symm_symm]
  rw [labelled_block_iff F m,square]
  rfl

/-- Number of blocks in the specified test family whose image fails. -/
noncomputable def missesFor {X Y : Type*} (C : Finset (Finset Y)) (u : X ↪ Y) (A : Finset (Finset X)) : ℕ := by
  classical
  exact (A.filter (fun B ↦ B.map u∉C)).card

theorem missesFor_eq {X Y : Type*} [DecidableEq Y] (C : Finset (Finset Y)) (u : X ↪ Y) (A : Finset (Finset X)) :
    missesFor C u A=(A.filter (fun B ↦ B.map u∉C)).card := by
  unfold missesFor
  apply congrArg card
  ext B
  simp only [mem_filter]

theorem labelled_distance_budget (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (q r : ℕ)
    (order : Fintype.card E=q) (large : 2<q) (square : Fintype.card K=q^2)
    (room : (r-1)*(2*q+4)^2<q*(q^2+1)) :
    let D := Sublines.blocks E.subtype l
    let C := Sublines.blocks F.subtype m
    D.card=q*(q^2+1) ∧ ∃ S⊆D,S.card=r*(2*q+4) ∧ ∀ u : V ↪ W,
      0<missesFor C u D → q*(q^2+1)≤(2*q+4)*missesFor C u D ∧ r≤missesFor C u S := by
  classical
  let D := Sublines.blocks E.subtype l
  let C := Sublines.blocks F.subtype m
  have dl : (design E).map l.finsetCongr.symm.toEmbedding=D := label_design E l
  have count : D.card=q*(q^2+1) := (congrArg card dl.symm).trans
    ((card_map _).trans (circle_distance_range E q order large square).2.1)
  obtain ⟨T,ht,size,tests⟩ := robust_circle_tests E q order large square r room
  let S := T.map l.finsetCongr.symm.toEmbedding
  have sub : S⊆D := dl ▸ map_subset_map.mpr ht
  refine ⟨count,S,sub,(card_map _).trans size,?_⟩
  intro u
  let h := (l.symm.toEmbedding.trans u).trans m.toEmbedding
  have whole : (D.filter (fun B ↦ B.map u∉C)).card=(failed E F h).card :=
    dl ▸ labelled_failures F l m u _
  have part : (S.filter (fun B ↦ B.map u∉C)).card=(T∩failed E F h).card := by
    apply (labelled_failures F l m u T).trans
    apply congrArg card
    ext B
    by_cases bt : B∈T
    · simp [bt,failed,ht bt,h]
    · simp [bt]
  rw [missesFor_eq,missesFor_eq,whole,part]
  intro positive
  have bad := card_pos.mp positive
  exact ⟨quadratic_failure_bound E F q order large square h bad,(tests F h).1 bad⟩

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.label_design
#print axioms Erdos722.CircleTestDistance.labelled_failures
#print axioms Erdos722.CircleTestDistance.labelled_distance_budget
#print axioms Erdos722.CircleTestDistance.missesFor
#print axioms Erdos722.CircleTestDistance.missesFor_eq
