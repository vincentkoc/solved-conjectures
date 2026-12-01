import Erdos722FortyOneResidualComponents
import Mathlib.Logic.Relation

/-! The selectable units of the exact cover are whole connected components
of the graph computed before any pole labels or quartets have been chosen. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [DecidableEq X] [Fintype X]

def MateEdge (P : Finset (Finset X)) (Q R : Finset X) : Prop :=
  Candidate P Q ∧ Candidate P R ∧ ∃ A⊆Q,A.card=2 ∧ R=mate P A Q

def component (P : Finset (Finset X)) (Q : Finset X) : Finset (Finset X) :=
  univ.filter fun R ↦ Relation.EqvGen (MateEdge P) Q R

theorem component_spec {P : Finset (Finset X)} {Q R : Finset X} :
    R∈component P Q ↔ Relation.EqvGen (MateEdge P) Q R := by simp [component]

theorem in_own_component (P : Finset (Finset X)) (Q : Finset X) : Q∈component P Q :=
  component_spec.mpr (.refl Q)

theorem component_eq {P : Finset (Finset X)} {Q R : Finset X} (h : R∈component P Q) :
    component P R=component P Q := by
  have qr := component_spec.mp h
  ext B
  simp only [component_spec]
  exact ⟨fun rb ↦ .trans _ _ _ qr rb,fun qb ↦ .trans _ _ _ (.symm _ _ qr) qb⟩

theorem mate_twice {P : Finset (Finset X)} {Q A : Finset X} (q : Candidate P Q) (aq : A⊆Q) (size : A.card=2) :
    mate P A (mate P A Q)=Q := by
  ext x
  have qa (hx : x∈Q) (out : x∉A) : x∈neighbours P A := by
    have ht : (insert x A).card=3 := by simp [out,size]
    exact mem_filter.mpr ⟨mem_univ _,out,(q.2.2 _ (insert_subset hx aq) ht).1⟩
  simp only [mate,mem_union,mem_sdiff]
  have sub : x∈A → x∈Q := fun hx ↦ aq hx
  tauto

theorem closed_component {P S : Finset (Finset X)} {c : Finset X → Bool} (cover : QuartetCover P S c)
    {Q R : Finset X} (link : R∈component P Q) : Q∈S ↔ R∈S := by
  have chain := component_spec.mp link
  clear link
  induction chain with
  | rel U V e =>
    obtain ⟨u,_,A,sub,size,rfl⟩ := e
    constructor
    · exact fun h ↦ (cover.forced U h A sub size).1
    · intro h
      have h' := (cover.forced _ h A (subset_union_left : A⊆mate P A U) size).1
      rwa [mate_twice u sub size] at h'
  | refl U => exact Iff.rfl
  | symm U V _ ih => exact ih.symm
  | trans U V W _ _ h₁ h₂ => exact h₁.trans h₂

def touches (L : Finset (Finset X)) (T : Finset X) := ∃ Q∈L,T⊆Q

structure UsableComponent (P L : Finset (Finset X)) : Prop where
  whole : ∃ Q,L=component P Q
  candidates : ∀ Q∈L,Candidate P Q
  simple : ∀ T : Finset X,T.card=3 → ∀ Q∈L,T⊆Q → ∀ R∈L,T⊆R → Q=R
  bipartite : ∃ c : Finset X → Bool,∀ Q∈L,∀ A⊆Q,A.card=2 → mate P A Q∈L ∧ c (mate P A Q)≠c Q

structure ComponentPartition (P : Finset (Finset X)) (K : Finset (Finset (Finset X))) : Prop where
  usable : ∀ L∈K,UsableComponent P L
  exactCover : ∀ T : Finset X,T.card=3 → uncovered P T → T∉groups P → ∃! L,L∈K ∧ touches L T

theorem identify_component {P L : Finset (Finset X)} (good : UsableComponent P L) {Q : Finset X} (q : Q∈L) :
    component P Q=L := by
  obtain ⟨R,eq⟩ := good.whole
  rw [eq] at q ⊢
  exact component_eq q

theorem choose_components {P S : Finset (Finset X)} {c : Finset X → Bool} (cover : QuartetCover P S c) :
    ComponentPartition P (S.image (component P)) := by
  have inside {Q R : Finset X} (q : Q∈S) (r : R∈component P Q) := (closed_component cover r).mp q
  constructor
  · intro L hL
    obtain ⟨Q,q,rfl⟩ := mem_image.mp hL
    refine ⟨⟨Q,rfl⟩,fun _ v ↦ cover.candidates _ (inside q v),?_,⟨c,?_⟩⟩
    · intro T ht U u tu V v tv
      exact selected_intersect cover ht (inside q u) tu (inside q v) tv
    · intro U u A au size
      obtain ⟨r,col⟩ := cover.forced U (inside q u) A au size
      have edge : MateEdge P U (mate P A U) :=
        ⟨cover.candidates U (inside q u),cover.candidates _ r,A,au,size,rfl⟩
      exact ⟨component_spec.mpr (.trans _ _ _ (component_spec.mp u) (.rel _ _ edge)),col⟩
  · intro T ht free ng
    obtain ⟨Q,⟨q,tq⟩,uniq⟩ := cover.cover T ht free ng
    refine ⟨component P Q,⟨mem_image.mpr ⟨Q,q,rfl⟩,Q,in_own_component P Q,tq⟩,?_⟩
    rintro L ⟨hL,R,r,tr⟩
    obtain ⟨U,u,rfl⟩ := mem_image.mp hL
    have eq := uniq R ⟨inside u r,tr⟩
    exact eq ▸ (component_eq r).symm

theorem assemble_components {P : Finset (Finset X)} {K : Finset (Finset (Finset X))}
    (part : ComponentPartition P K) : ∃ c,QuartetCover P (K.biUnion id) c := by
  let localColour (L : Finset (Finset X)) : Finset X → Bool :=
    if h : L∈K then (part.usable L h).bipartite.choose else fun _ ↦ false
  let c (Q : Finset X) := localColour (component P Q) Q
  have located {Q : Finset X} (q : Q∈K.biUnion id) : component P Q∈K := by
    obtain ⟨L,l,u⟩ := mem_biUnion.mp q
    rwa [identify_component (part.usable L l) u]
  refine ⟨c,?_,?_,?_⟩
  · intro Q q
    exact (part.usable _ (located q)).candidates Q (in_own_component P Q)
  · intro T ht free ng
    obtain ⟨L,⟨l,Q,q,tq⟩,uniq⟩ := part.exactCover T ht free ng
    refine ⟨Q,⟨mem_biUnion.mpr ⟨L,l,q⟩,tq⟩,?_⟩
    rintro R ⟨r,tr⟩
    obtain ⟨V,v,rv⟩ := mem_biUnion.mp r
    have eq := uniq V ⟨v,R,rv,tr⟩
    exact (part.usable L l).simple T ht R (eq ▸ rv) tr Q q tq
  · intro Q q A sub size
    have h := located q
    have good := part.usable _ h
    obtain ⟨r,col⟩ := good.bipartite.choose_spec Q (in_own_component P Q) A sub size
    refine ⟨mem_biUnion.mpr ⟨_,h,r⟩,?_⟩
    simpa only [c,component_eq r,localColour,dif_pos h] using col

#print axioms MateEdge
#print axioms component
#print axioms component_spec
#print axioms in_own_component
#print axioms component_eq
#print axioms mate_twice
#print axioms closed_component
#print axioms touches
#print axioms UsableComponent
#print axioms ComponentPartition
#print axioms identify_component
#print axioms choose_components
#print axioms assemble_components
end
end Erdos722.FortyOneCompletion
