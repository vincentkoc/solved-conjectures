import Erdos722FortyOnePureCompletion

/-! A certificate on the pure packing reconstructs the original design. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def restored (P S : Finset (Finset X)) := P ∪ groups P ∪ S

theorem restored_spec {P S : Finset (Finset X)} {B : Finset X} :
    B∈restored P S ↔ B∈P ∨ B∈groups P ∨ B∈S := by simp [restored]

theorem selected_intersect {P S : Finset (Finset X)} {c : Finset X → Bool} (cover : QuartetCover P S c)
    {T B C : Finset X} (ht : T.card=3) (b : B∈S) (tb : T⊆B) (h : C∈S) (tc : T⊆C) : B=C := by
  obtain ⟨free,ng⟩ := (cover.candidates B b).2.2 T tb ht
  exact (cover.cover T ht free ng).unique ⟨b,tb⟩ ⟨h,tc⟩

theorem restore_triples {P S : Finset (Finset X)} {c : Finset X → Bool} (data : PureData P)
    (cover : QuartetCover P S c) {T : Finset X} (ht : T.card=3) :
    ∃! B,B∈restored P S ∧ T⊆B := by
  have eq_group (B : Finset X) (hb : B∈groups P) (sub : T⊆B) : T=B :=
    eq_of_subset_of_card_le sub (by rw [(group_spec.mp hb).1,ht])
  by_cases free : uncovered P T
  · by_cases group : T∈groups P
    · refine ⟨T,⟨restored_spec.mpr (Or.inr (Or.inl group)),Subset.rfl⟩,?_⟩
      rintro B ⟨hb,sub⟩
      rcases restored_spec.mp hb with p|g|s
      · exact (free ⟨B,p,sub⟩).elim
      · exact (eq_group B g sub).symm
      · exact ((cover.candidates B s).2.2 T sub ht).2 group |>.elim
    · obtain ⟨Q,⟨hq,tq⟩,uniq⟩ := cover.cover T ht free group
      refine ⟨Q,⟨restored_spec.mpr (Or.inr (Or.inr hq)),tq⟩,?_⟩
      rintro B ⟨hb,sub⟩
      rcases restored_spec.mp hb with p|g|s
      · exact (free ⟨B,p,sub⟩).elim
      · exact (group (eq_group B g sub ▸ g)).elim
      · exact uniq B ⟨s,sub⟩
  · obtain ⟨B,hb,sub⟩ := not_not.mp free
    refine ⟨B,⟨restored_spec.mpr (Or.inl hb),sub⟩,?_⟩
    rintro C ⟨hc,inc⟩
    rcases restored_spec.mp hc with p|g|s
    · exact data.packing T ht C p inc B hb sub
    · exact ((group_spec.mp g).2.1 ⟨B,hb,eq_group C g inc ▸ sub⟩).elim
    · exact (((cover.candidates C s).2.2 T inc ht).1 ⟨B,hb,sub⟩).elim

theorem quartet_through {P S : Finset (Finset X)} {c : Finset X → Bool} (data : PureData P)
    (cover : QuartetCover P S c) {A : Finset X} (size : A.card=2) (out : ¬inGroup (groups P) A) :
    ∃ Q∈S,A⊆Q := by
  have degree := data.degrees A size
  rw [if_neg out] at degree
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(neighbours P A).card by omega)
  obtain ⟨_,away,free⟩ := mem_filter.mp hx
  have ht : (insert x A).card=3 := by simp [away,size]
  have ng : insert x A∉groups P := fun mem ↦ out ⟨_,mem,ht,subset_insert x A⟩
  obtain ⟨Q,⟨hq,inc⟩,_⟩ := cover.cover _ ht free ng
  exact ⟨Q,hq,(subset_insert x A).trans inc⟩

theorem selected_pair {P S : Finset (Finset X)} {c : Finset X → Bool} (cover : QuartetCover P S c)
    {A Q B : Finset X} (size : A.card=2) (q : Q∈S) (aq : A⊆Q) (b : B∈S) (ab : A⊆B) :
    B=Q ∨ B=mate P A Q := by
  have four := (cover.candidates B b).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(B \ A).card by rw [card_sdiff_of_subset ab,four,size];decide)
  obtain ⟨xb,out⟩ := mem_sdiff.mp hx
  have ht : (insert x A).card=3 := by simp [out,size]
  have inc := insert_subset xb ab
  by_cases xq : x∈Q
  · exact Or.inl (selected_intersect cover ht b inc q (insert_subset xq aq))
  · have free := ((cover.candidates B b).2.2 _ inc ht).1
    have xn : x∈neighbours P A := mem_filter.mpr ⟨mem_univ _,out,free⟩
    have xm : x∈mate P A Q := mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨xn,xq⟩))
    exact Or.inr (selected_intersect cover ht b inc (cover.forced Q q A aq size).1
      (insert_subset xm (subset_union_left : A⊆mate P A Q)))

theorem restore_rows {P S : Finset (Finset X)} {c : Finset X → Bool} (data : PureData P)
    (cover : QuartetCover P S c) : LabelledRows (restored P S) c := by
  have find3 (B : Finset X) (hb : B∈restored P S) (sz : B.card=3) : B∈groups P := by
    rcases restored_spec.mp hb with p|g|q
    · have := data.fives B p;omega
    · exact g
    · have := (cover.candidates B q).1;omega
  have find4 (B : Finset X) (hb : B∈restored P S) (sz : B.card=4) : B∈S := by
    rcases restored_spec.mp hb with p|g|q
    · have := data.fives B p;omega
    · have := (group_spec.mp g).1;omega
    · exact q
  constructor
  · intro B hb
    rcases restored_spec.mp hb with p|g|q
    · exact Or.inr (Or.inr (data.fives B p))
    · exact Or.inl (group_spec.mp g).1
    · exact Or.inr (Or.inl (cover.candidates B q).1)
  · exact fun _ ht ↦ restore_triples data cover ht
  · intro A b size
    by_cases grouped : inGroup (groups P) A
    · obtain ⟨G,g,three,ag⟩ := grouped
      refine ⟨G,⟨restored_spec.mpr (Or.inr (Or.inl g)),ag,Or.inl three⟩,?_⟩
      rintro B ⟨hb,ab,small|⟨four,_⟩⟩
      · obtain ⟨x,hx⟩ := card_pos.mp (show 0<A.card by omega)
        exact (data.partition {x} (card_singleton _)).unique
          ⟨find3 B hb small,singleton_subset_iff.mpr (ab hx)⟩ ⟨g,singleton_subset_iff.mpr (ag hx)⟩
      · exact ((cover.candidates B (find4 B hb four)).2.1 A ab size ⟨G,g,three,ag⟩).elim
    · obtain ⟨Q,q,aq⟩ := quartet_through data cover size grouped
      let R := mate P A Q
      obtain ⟨r,opposite⟩ := cover.forced Q q A aq size
      have ar : A⊆R := subset_union_left
      have both (B : Finset X) (hb : B∈restored P S) (ab : A⊆B)
          (h : B.card=3 ∨ B.card=4 ∧ c B=b) : (B=Q ∨ B=R) ∧ c B=b := by
        rcases h with g|⟨four,cb⟩
        · exact (grouped ⟨B,find3 B hb g,g,ab⟩).elim
        · exact ⟨selected_pair cover size q aq (find4 B hb four) ab,cb⟩
      by_cases cb : c Q=b
      · refine ⟨Q,⟨restored_spec.mpr (Or.inr (Or.inr q)),aq,Or.inr ⟨(cover.candidates Q q).1,cb⟩⟩,?_⟩
        rintro B ⟨hb,ab,h⟩
        obtain ⟨eq,col⟩ := both B hb ab h
        exact eq.resolve_right (fun e ↦ opposite (show c R=c Q from (congrArg c e).symm.trans (col.trans cb.symm)))
      · have rb : c R=b := by
          exact (show ∀ x y z : Bool,x≠y → y≠z → x=z by decide) _ _ _ opposite cb
        refine ⟨R,⟨restored_spec.mpr (Or.inr (Or.inr r)),ar,Or.inr ⟨(cover.candidates R r).1,rb⟩⟩,?_⟩
        rintro B ⟨hb,ab,h⟩
        obtain ⟨eq,col⟩ := both B hb ab h
        exact eq.resolve_left (fun e ↦ cb (e ▸ col))
  · intro A size
    obtain ⟨G,⟨g,ag⟩,uniq⟩ := data.partition A size
    exact ⟨G,⟨restored_spec.mpr (Or.inr (Or.inl g)),ag,(group_spec.mp g).1⟩,
      fun B h ↦ uniq B ⟨find3 B h.1 h.2.2,h.2.1⟩⟩

theorem pure_packing_iff :
    (∃ H : Finset (Finset (X ⊕ Bool)),H.IsBlockDesign 3 5) ↔
      ∃ P S : Finset (Finset X),PureData P ∧ ∃ c,QuartetCover P S c := by
  rw [two_pole_iff]
  constructor
  · rintro ⟨D,rows,c,col⟩
    exact ⟨_,_,extract_pure rows,c,extract_cover rows col⟩
  · rintro ⟨P,S,data,c,cover⟩
    exact ⟨_,(uncolour (restore_rows data cover)).1,c,(uncolour (restore_rows data cover)).2⟩

#print axioms restored
#print axioms restored_spec
#print axioms selected_intersect
#print axioms restore_triples
#print axioms quartet_through
#print axioms selected_pair
#print axioms restore_rows
#print axioms pure_packing_iff
end
end Erdos722.FortyOneCompletion
