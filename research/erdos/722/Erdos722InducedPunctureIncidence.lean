import Erdos722TwoHoleSublineCriterion

/-! Comparison with the canonical block-design predicate on the induced
point type obtained by erasing the hole. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K V P : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

private theorem lift_points [Fintype V] (j : V ↪ P) (B : Finset P)
    (inc : ∀ p∈B, ∃ x, j x=p) : ∃ C : Finset V,C.map j=B := by
  classical
  refine ⟨univ.filter (fun x ↦ j x∈B),?_⟩
  ext p
  simp only [mem_map,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨x,h,rfl⟩
    exact h
  · intro h
    obtain ⟨x,hx⟩ := inc p h
    exact ⟨x,hx ▸ h,hx⟩

theorem centered_triple [Fintype K] (t : OnePoint K) (T : Finset (OnePoint K)) (size : T.card=3)
    (away : t∉T) : ∃! B, centered t B ∧ T⊆B := by
  classical
  let V := {p : OnePoint K // p≠t}
  let e := Equiv.refl V
  let j := punctureLabel e
  have lifts (L : Finset (OnePoint K)) (out : t∉L) : ∃ C : Finset V,C.map j=L :=
    lift_points j L (fun x hx ↦ ⟨⟨x,fun he ↦ out (he ▸ hx)⟩,rfl⟩)
  obtain ⟨A,ha⟩ := lifts T away
  obtain ⟨C,⟨hc,ac⟩,uniq⟩ := (hole_isBlockDesign e).2 A (by simpa only [←ha,card_map] using size)
  refine ⟨C.map j,⟨(mem_holeFamily e C).mp hc,ha ▸ map_subset_map.mpr ac⟩,?_⟩
  rintro B ⟨hb,tb⟩
  obtain ⟨D,hd⟩ := lifts B (center_omitted hb)
  have dc := uniq D ⟨(mem_holeFamily e D).mpr (hd ▸ hb),map_subset_map.mp (show A.map j⊆D.map j by rwa [ha,hd])⟩
  rw [←hd,dc]

/-- The entire induced block family, on exactly the points in the subset
different from the chosen hole. -/
noncomputable def induced (U : Finset (OnePoint K)) (t : OnePoint K) : Finset (Finset ↥(U.erase t)) := by
  classical
  exact univ.filter fun B ↦ centered t (B.map (Function.Embedding.subtype _))

omit [CharP K 2] in
theorem mem_induced (U : Finset (OnePoint K)) (t : OnePoint K) (B : Finset ↥(U.erase t)) :
    B∈induced U t ↔ centered t (B.map (Function.Embedding.subtype _)) := by
  classical
  simp [induced]

theorem induced_iff_closed [Fintype K] (U : Finset (OnePoint K)) (t : OnePoint K) :
    (induced U t).IsBlockDesign 3 4 ↔ closedAt t U := by
  classical
  let j := Function.Embedding.subtype (fun x ↦ x∈U.erase t)
  have sub (C : Finset ↥(U.erase t)) : C.map j ⊆ U.erase t := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    exact x.property
  have lift (L : Finset (OnePoint K)) (inc : L ⊆ U.erase t) : ∃ C : Finset ↥(U.erase t), C.map j=L :=
    lift_points j L (fun x hx ↦ ⟨⟨x,inc hx⟩,rfl⟩)
  constructor
  · intro design B hb h3
    obtain ⟨T,inc,size⟩ := exists_subset_card_eq h3
    have tb := inc.trans inter_subset_left
    have away : t∉T := fun h ↦ center_omitted hb (tb h)
    obtain ⟨A,ha⟩ := lift T (fun p h ↦ mem_erase.mpr ⟨fun he ↦ away (he ▸ h),(mem_inter.mp (inc h)).2⟩)
    obtain ⟨C,⟨hc,ac⟩,_⟩ := design.2 A (by simpa only [←ha,card_map] using size)
    have eq := (centered_triple t T size away).unique ⟨hb,tb⟩
      ⟨(mem_induced U t C).mp hc, ha ▸ map_subset_map.mpr ac⟩
    exact eq ▸ (sub C).trans (erase_subset _ _)
  · intro closed
    constructor
    · intro C hc
      obtain ⟨g,_,flat⟩ := (mem_induced U t C).mp hc
      simpa only [move,card_map] using flat.2.1
    · intro A ha
      have outside : t∉A.map j := fun h ↦ (mem_erase.mp (sub A h)).1 rfl
      obtain ⟨B,⟨hb,inc⟩,uniq⟩ := centered_triple t (A.map j) (by simpa only [card_map] using ha) outside
      have good : B⊆U := closed B hb (by
        rw [←ha,←card_map (f:=j)]
        exact card_le_card (Finset.subset_inter inc ((sub A).trans (erase_subset _ _))))
      obtain ⟨C,hc⟩ := lift B (fun p hp ↦ mem_erase.mpr ⟨fun he ↦ center_omitted hb (he ▸ hp),good hp⟩)
      refine ⟨C,⟨(mem_induced U t C).mpr (hc ▸ hb),map_subset_map.mp (hc ▸ inc)⟩,?_⟩
      rintro D ⟨hd,ad⟩
      apply Finset.map_injective j
      exact (uniq (D.map j) ⟨(mem_induced U t D).mp hd,map_subset_map.mpr ad⟩).trans hc.symm

#print axioms centered_triple
#print axioms induced_iff_closed
end Erdos722.TwoPunctures
