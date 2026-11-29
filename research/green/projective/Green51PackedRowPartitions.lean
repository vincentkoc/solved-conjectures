import Green51ParityBinPacking

/-! # Realizing multiplicities by a partition of actual directions -/

namespace Green51AffineRows
open Finset
variable {ι:Type*} [DecidableEq ι]

theorem take_weights (A:Finset ι) (v:ι → Col) (w:Cell) (sub:w≤weights A v) :
    ∃ B⊆A,weights B v=w := by
  classical
  have existsCell (c:Col) : ∃ C⊆A.filter (fun i => v i=c),C.card=w c :=
    exists_subset_card_eq (sub c)
  choose C subset size using existsCell
  let B := univ.biUnion C
  have mem (i:ι) : i∈B ↔ i∈C (v i) := by
    constructor
    · intro h
      obtain ⟨c,_,hc⟩ := mem_biUnion.mp h
      have eq := (mem_filter.mp (subset c hc)).2
      simpa [eq] using hc
    · intro h
      exact mem_biUnion.mpr ⟨_,mem_univ _,h⟩
  refine ⟨B,fun i hi => (mem_filter.mp (subset _ ((mem i).mp hi))).1,?_⟩
  funext c
  have eq : B.filter (fun i => v i=c)=C c := by
    ext i
    rw [mem_filter,mem]
    constructor
    · rintro ⟨h,e⟩;rwa [e] at h
    · intro h
      have e := (mem_filter.mp (subset c h)).2
      exact ⟨e ▸ h,e⟩
  exact (congrArg card eq).trans (size c)

theorem weights_diff {A B:Finset ι} (sub:B⊆A) (v:ι → Col) :
    weights (A \ B) v+weights B v=weights A v := by
  funext c
  have eq : (A \ B).filter (fun i => v i=c) =
      A.filter (fun i => v i=c) \ B.filter (fun i => v i=c) := by
    ext i
    simp only [mem_sdiff,mem_filter]
    tauto
  exact (congrArg (·+(B.filter (fun i => v i=c)).card) (congrArg card eq)).trans
    (card_sdiff_add_card_eq_card (filter_subset_filter _ sub))

theorem realize_list (L:List Cell) (A:Finset ι) (v:ι → Col) (total:L.sum=weights A v) :
    ∃ P:Fin L.length → Finset ι,(∀ j,P j⊆A) ∧ (∀ j,weights (P j) v=L.get j) ∧
      ∀ i∈A,∃! j,i∈P j := by
  classical
  induction L generalizing A with
  | nil =>
    refine ⟨Fin.elim0,fun j => j.elim0,fun j => j.elim0,?_⟩
    intro i h
    have e := congrFun total (v i)
    change 0=(A.filter _).card at e
    have pos := card_pos.mpr (show (A.filter (fun a => v a=v i)).Nonempty from ⟨i,mem_filter.mpr ⟨h,rfl⟩⟩)
    omega
  | cons x xs ih =>
    rw [List.sum_cons] at total
    have bound : x≤weights A v := by rw [←total];exact le_add_of_nonneg_right zero_le
    obtain ⟨B,sub,size⟩ := take_weights A v x bound
    have rest : xs.sum=weights (A \ B) v := by
      have partition := weights_diff sub v
      rw [size,←total,add_comm] at partition
      exact (add_left_cancel partition).symm
    obtain ⟨T,ts,tw,unique⟩ := ih (A \ B) rest
    refine ⟨Fin.cases B T,Fin.cases sub (fun j => (ts j).trans sdiff_subset),
      Fin.cases size (fun j => tw j),?_⟩
    intro i hi
    by_cases chosen:i∈B
    · refine ⟨0,chosen,?_⟩
      intro j
      refine Fin.cases (by simp) (fun l h => ?_) j
      exact ((mem_sdiff.mp (ts l h)).2 chosen).elim
    · obtain ⟨j,hj,alone⟩ := unique i (mem_sdiff.mpr ⟨hi,chosen⟩)
      refine ⟨j.succ,hj,?_⟩
      intro l
      refine Fin.cases (fun h => (chosen h).elim) (fun k h => congrArg Fin.succ (alone k h)) l

theorem realize {A:Finset ι} {v:ι → Col} {k:ℕ} (pack:Packed (weights A v) k) :
    ∃ P:Fin k → Finset ι,(∀ j,P j⊆A) ∧ (∀ j r,((P j).filter (fun i => hit (v i) r)).card%2=1) ∧
      ∀ i∈A,∃! j,i∈P j := by
  obtain ⟨L,total,rfl,each⟩ := pack
  obtain ⟨P,sub,size,unique⟩ := realize_list L A v total
  refine ⟨P,sub,fun j r => ?_,unique⟩
  rw [←mass_weights,size]
  exact each (L.get j) (List.get_mem _ _) r
end Green51AffineRows

#print axioms Green51AffineRows.take_weights
#print axioms Green51AffineRows.weights_diff
#print axioms Green51AffineRows.realize_list
#print axioms Green51AffineRows.realize
