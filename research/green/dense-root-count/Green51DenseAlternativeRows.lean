import Green51GraphRowsIdentifiable
import Green51CompleteFunctionCounts
import Green51SmallRootCounting

/-! # Counting distinct rows with a smaller root from complete derivative maps -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Green51HyperplaneRoots
open Green51DirectionCounts Green51EventCounts Green51ProfileLaws Finset
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]

theorem one_hole_mem {B : Finset V} {u : V} (hu : u≠0) (hole : B+B=univ.erase u) :
    B∈uniqueRows V B.card := by
  have eq : missing B={u} := by
    ext x
    simp only [missing,hits,mem_filter,dirs,mem_erase,mem_univ,and_true,miss,hole,not_not,mem_singleton]
    exact ⟨And.right,fun h => ⟨h ▸ hu,h⟩⟩
  exact mem_filter.mpr ⟨by simp [menu],by rw [eq,card_singleton]⟩

theorem graph_count (C : Finset V) (zero : (0:V)∈C) {u : V} (hu : u≠0)
    (hole : C+C=univ.erase u) (hc : 1<C.card) (hw : 1<Fintype.card W) :
    (completeMaps W V).card ≤ (irregularRows (W×V) (C.card*Fintype.card W)).card := by
  apply card_le_card_of_injOn (fun f : W→V => originRow W C+graphRow f) _ (identifiable hole).injOn
  intro f hf
  have good : Complete f := (mem_filter.mp hf).2
  obtain ⟨sq,root,sz,ar⟩ := graph_alternative f good zero hu hole
  have neq : C.card+Fintype.card W ≠ C.card*Fintype.card W+1 := by
    obtain ⟨c,ce⟩ := Nat.exists_eq_add_of_le (show 2≤C.card by omega)
    obtain ⟨w,we⟩ := Nat.exists_eq_add_of_le (show 2≤Fintype.card W by omega)
    rw [ce,we]
    nlinarith
  apply mem_filter.mpr
  refine ⟨sz ▸ one_hole_mem (u:=((0:W),u)) (fun h => hu (congrArg Prod.snd h)) sq,_,root,?_⟩
  intro big
  exact neq (ar ▸ sz ▸ (mem_filter.mp big).2.2)

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.one_hole_mem
#print axioms Green51ExceptionalRoots.graph_count
