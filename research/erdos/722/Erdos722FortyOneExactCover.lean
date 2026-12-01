import Erdos722TwoPolePackingComponents

/-! A symmetry-free, two-pole exact-cover criterion for the published
existence question for a Steiner system S(3,5,41). -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

omit [Fintype X] in
theorem traces_lift (D : Finset (Finset X)) (tags : Finset X → Finset Bool) :
    traces (lift D tags)=D := by
  ext A
  simp [traces,lift]

theorem quintets_restored {P S : Finset (Finset X)} {c : Finset X → Bool}
    (data : PureData P) (cover : QuartetCover P S c) : quintets (restored P S)=P := by
  ext B
  change (B∈(restored P S).filter fun V ↦ V.card=5) ↔ B∈P
  rw [mem_filter,restored_spec]
  constructor
  · rintro ⟨p|g|q,five⟩
    · exact p
    · have := (group_spec.mp g).1;omega
    · have := (cover.candidates B q).1;omega
  · exact fun p ↦ ⟨Or.inl p,data.fives B p⟩

/-- This tests extension of a specified pure packing, preserving every
quintet disjoint from the labelled poles. -/
theorem extension_iff_components (P : Finset (Finset X)) :
    (∃ H : Finset (Finset (X ⊕ Bool)),H.IsBlockDesign 3 5 ∧ quintets (traces H)=P) ↔
      PureData P ∧ ∃ K,ComponentPartition P K := by
  constructor
  · rintro ⟨H,design,rfl⟩
    obtain ⟨t,h⟩ := recover_tags design
    have projected := (lift_iff _ _).mp (h.symm ▸ design)
    obtain ⟨c,hc⟩ := tag_colouring projected.1
    have eq : lift (traces H) (poleTags c)=lift (traces H) t :=
      image_congr fun B hb ↦ by rw [hc B hb]
    have labelled := (rows_iff_lift (traces H) c).mpr (eq.symm ▸ h.symm ▸ design)
    obtain ⟨rows,col⟩ := uncolour labelled
    exact ⟨extract_pure rows,_,choose_components (extract_cover rows col)⟩
  · rintro ⟨data,K,part⟩
    obtain ⟨c,cover⟩ := assemble_components part
    have labelled := restore_rows data cover
    exact ⟨_,(rows_iff_lift _ _).mp labelled,by rw [traces_lift,quintets_restored data cover]⟩

def options (P : Finset (Finset X)) (T : Finset X) :=
  univ.filter fun Q ↦ Candidate P Q ∧ T⊆Q

/-- Even before grouping quartets into forced components, a residual triple
has at most three candidate blocks in a packing passing the degree test. -/
theorem at_most_three {P : Finset (Finset X)} (data : PureData P) {T : Finset X} (ht : T.card=3) :
    (options P T).card≤3 := by
  obtain ⟨A,at',ha⟩ := exists_subset_card_eq (s:=T) (n:=2) (by omega)
  obtain ⟨x,out,tx⟩ := one_extra at' (by omega)
  by_cases nonempty : (options P T).Nonempty
  · obtain ⟨Q,q⟩ := nonempty
    obtain ⟨_,good,tq⟩ := mem_filter.mp q
    have extPair := good.2.1 A (at'.trans tq) ha
    have degree := data.degrees A ha
    rw [if_neg extPair] at degree
    have nx : x∈neighbours P A := mem_filter.mpr ⟨mem_univ _,out,tx ▸ (good.2.2 T tq ht).1⟩
    let U := (neighbours P A).erase x
    have bound : U.card=3 := by simp [U,card_erase_of_mem nx,degree]
    have sub : options P T⊆U.image (fun y ↦ insert y T) := by
      intro B mem
      obtain ⟨_,can,tb⟩ := mem_filter.mp mem
      obtain ⟨y,away,byEq⟩ := one_extra tb (by have := can.1;omega)
      have ya : y∉A := fun h ↦ away (at' h)
      have yb : y∈B := byEq ▸ mem_insert_self y T
      have free := (can.2.2 _ (insert_subset yb (at'.trans tb)) (by simp [ya,ha])).1
      have ny : y∈neighbours P A := mem_filter.mpr ⟨mem_univ _,ya,free⟩
      have yx : y≠x := fun eq ↦ away (eq ▸ tx ▸ mem_insert_self x A)
      exact mem_image.mpr ⟨y,mem_erase.mpr ⟨yx,ny⟩,byEq.symm⟩
    exact (card_le_card sub).trans (card_image_le.trans bound.le)
  · simp [not_nonempty_iff_eq_empty.mp nonempty]

omit [DecidableEq X] [Fintype X] in
theorem transport_design {Y : Type*} (e : X ≃ Y) {H : Finset (Finset X)} (design : H.IsBlockDesign 3 5) :
    (H.map e.finsetCongr.toEmbedding).IsBlockDesign 3 5 := by
  constructor
  · intro B hb
    obtain ⟨C,hc,rfl⟩ := mem_map.mp hb
    simpa [Equiv.finsetCongr_apply] using design.1 C hc
  · intro T ht
    obtain ⟨U,rfl⟩ := e.finsetCongr.surjective T
    have hu : U.card=3 := by simpa [Equiv.finsetCongr_apply] using ht
    obtain ⟨B,⟨hb,sub⟩,uniq⟩ := design.2 U hu
    refine ⟨e.finsetCongr B,⟨mem_map.mpr ⟨_,hb,rfl⟩,map_subset_map.mpr sub⟩,?_⟩
    rintro S ⟨hs,inc⟩
    obtain ⟨C,hc,rfl⟩ := mem_map.mp hs
    exact congrArg e.finsetCongr (uniq C ⟨hc,map_subset_map.mp inc⟩)

/-- Exact unrestricted finite host predicate. The certificate uses only the
39 regular points. The two labelled poles may be chosen before relabelling. -/
theorem forty_one_iff :
    (∃ H : Finset (Finset (Fin 41)),H.IsBlockDesign 3 5) ↔
      ∃ P : Finset (Finset (Fin 39)),PureData P ∧ ∃ K,ComponentPartition P K := by
  let e : (Fin 39 ⊕ Bool) ≃ Fin 41 := Fintype.equivOfCardEq (by simp)
  constructor
  · rintro ⟨H,design⟩
    let D := H.map e.symm.finsetCongr.toEmbedding
    exact ⟨quintets (traces D),(extension_iff_components _).mp ⟨D,transport_design e.symm design,rfl⟩⟩
  · rintro ⟨P,certificate⟩
    obtain ⟨D,hD,_⟩ := (extension_iff_components P).mpr certificate
    exact ⟨_,transport_design e hD⟩

#print axioms traces_lift
#print axioms quintets_restored
#print axioms extension_iff_components
#print axioms options
#print axioms at_most_three
#print axioms transport_design
#print axioms forty_one_iff
end
end Erdos722.FortyOneCompletion
