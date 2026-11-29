import Erdos722FixedSubsystemPacking
import Erdos722SublineRefinementModels

/-! A master block of the Witt subline refinement supplies a closed Steiner
subsystem. The same argument applies to any ordinary Steiner refinement model. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv BlockRefinements
noncomputable section

theorem closed_subsystem {v t k : ℕ} {D F : DesignFamily v} {U : Finset (Fin v)}
    (design : D.IsBlockDesign t k) (loc : Local U F t k) (included : F⊆D) (tk : t≤k) :
    inside D U=F ∧ ∀ A∈D, ¬A⊆U → (A∩U).card<t := by
  have contained (A : Finset (Fin v)) (inD : A∈D) (rank : t≤(A∩U).card) : A∈F := by
    obtain ⟨S,sub,size⟩ := exists_subset_card_eq rank
    obtain ⟨B,⟨hB,sB⟩,_⟩ := loc.2 S (sub.trans inter_subset_right) size
    have eq := (design.2 S size).unique ⟨inD,sub.trans inter_subset_left⟩ ⟨included hB,sB⟩
    exact eq ▸ hB
  constructor
  · ext A
    constructor
    · intro h
      obtain ⟨inD,sub⟩ := mem_filter.mp h
      exact contained _ inD (by rw [inter_eq_left.mpr sub,design.1 _ inD];exact tk)
    · intro h
      exact mem_filter.mpr ⟨included h,(loc.1 _ h).1⟩
  · intro A hA out
    exact lt_of_not_ge fun rank => out ((loc.1 A (contained _ hA rank)).1)

theorem has_external {v t k : ℕ} {D : DesignFamily v} (design : D.IsBlockDesign t k)
    (ht : 0<t) (tv : t≤v) (U : Finset (Fin v)) (hu : U.card<v) : ∃ A∈D, ¬A⊆U := by
  obtain ⟨x,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show U.card < (univ : Finset (Fin v)).card by simpa)
  obtain ⟨S,sub,_,size⟩ := exists_subsuperset_card_eq (subset_univ ({x} : Finset (Fin v)))
    (by simp;omega : ({x} : Finset (Fin v)).card≤t) (by simpa using tv)
  obtain ⟨A,⟨inD,inc⟩,_⟩ := design.2 S size
  exact ⟨A,inD,fun h => out (h (inc (sub (mem_singleton_self x))))⟩

theorem model_with_subsystem {v t k u : ℕ} (M : Model (Fin v) t k u) (tv : t≤v) :
    ∃ (D : DesignFamily v) (U : Finset (Fin v)), D.IsBlockDesign t k ∧ U.card=u ∧
      Local U (inside D U) t k ∧ (inside D U).card=M.pattern.card ∧
      ∀ A∈D, ¬A⊆U → (A∩U).card<t := by
  classical
  obtain ⟨S,_,size⟩ := exists_subset_card_eq (s:=(univ : Finset (Fin v))) (n:=t) (by simpa using tv)
  obtain ⟨U,⟨inM,_⟩,_⟩ := M.design.2 S size
  let w : M.Word := fun _ => 1
  have loc := M.layers_local w inM
  have included : M.layers w U⊆M.blocks w := fun _ h => mem_biUnion.mpr ⟨U,inM,h⟩
  obtain ⟨eq,closed⟩ := closed_subsystem (M.ordinary w) loc included M.order
  refine ⟨M.blocks w,U,M.ordinary w,M.design.1 _ inM,eq ▸ loc,?_,closed⟩
  rw [eq]
  simp only [Model.layers,dif_pos inM,Model.table_card]

/-- A closed S(3,6,5^a+1) on a master block of an S(3,6,5^(2a)+1). -/
theorem six_point_subsystems (a : ℕ) (ha : 0<a) :
    ∃ (D : DesignFamily ((5^a)^2+1)) (U : Finset (Fin ((5^a)^2+1))),
      D.IsBlockDesign 3 6 ∧ U.card=5^a+1 ∧ Local U (inside D U) 3 6 ∧
      (inside D U).card*20=(5^a+1).choose 3 ∧ ∀ A∈D, ¬A⊆U → (A∩U).card<3 := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨M⟩ := subline_model 5 1 a 2 (by decide) ha (by decide) (by decide)
  simp only [pow_one] at M
  have low : 5≤5^a := Nat.le_self_pow (Nat.ne_of_gt ha) _
  obtain ⟨D,U,design,size,loc,card,closed⟩ := model_with_subsystem M (by nlinarith)
  refine ⟨D,U,design,size,loc,?_,closed⟩
  rw [card]
  simpa only [Fintype.card_fin,show (6:ℕ).choose 3=20 by decide] using design_size M.inner

#print axioms closed_subsystem
#print axioms has_external
#print axioms model_with_subsystem
#print axioms six_point_subsystems
end
end Erdos722.SubsystemPacking
