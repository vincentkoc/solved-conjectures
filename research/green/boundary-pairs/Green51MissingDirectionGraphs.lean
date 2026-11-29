import Green51MissingCubeCounts

/-! # Choosing one point on each occupied matching edge -/

open scoped Pointwise

namespace Green51MatchingProfiles
open Finset
open scoped Classical Pointwise
abbrev F := ZMod 2
variable {W : Type*} [Fintype W] [DecidableEq W]

def graphLike (B : Finset (W × F)) : Prop :=
  ∀ w a b, (w,a)∈B → (w,b)∈B → a=b

def proj (B : Finset (W × F)) := B.image Prod.fst

def graph (D : Finset W) (f : D → F) : Finset (W × F) :=
  D.attach.map ⟨fun x => (x.val,f x),fun _ _ eq => Subtype.ext (congrArg Prod.fst eq)⟩

omit [Fintype W] [DecidableEq W] in
theorem mem_graph (D : Finset W) (f : D→F) (w : W) (a : F) :
    (w,a)∈graph D f ↔ ∃ h : w∈D, f ⟨w,h⟩=a := by
  constructor
  · intro mem
    obtain ⟨⟨x,hx⟩,_,eq⟩ := mem_map.mp mem
    change (x,f ⟨x,hx⟩)=(w,a) at eq
    cases eq
    exact ⟨hx,rfl⟩
  · rintro ⟨h,rfl⟩
    exact mem_map.mpr ⟨⟨w,h⟩,mem_attach _ _,rfl⟩

omit [Fintype W] [DecidableEq W] in
theorem graph_like (D : Finset W) (f : D→F) : graphLike (graph D f) := by
  intro w a b ha hb
  obtain ⟨h,aEq⟩ := (mem_graph ..).1 ha
  obtain ⟨_,bEq⟩ := (mem_graph ..).1 hb
  exact aEq.symm.trans bEq

omit [Fintype W] in
theorem graph_proj (D : Finset W) (f : D→F) : proj (graph D f)=D := by
  ext w
  constructor
  · intro hw
    obtain ⟨⟨x,a⟩,mem,rfl⟩ := mem_image.mp hw
    exact ((mem_graph _ _ _ _).1 mem).choose
  · intro hw
    exact mem_image.mpr ⟨(w,f ⟨w,hw⟩),(mem_graph ..).2 ⟨hw,rfl⟩,rfl⟩

noncomputable def graphEquiv (D : Finset W) :
    (D → F) ≃ {B : Finset (W × F) // proj B=D ∧ graphLike B} := by
  classical
  let f := fun p : D→F => (⟨graph D p,graph_proj D p,graph_like D p⟩ :
    {B : Finset (W × F) // proj B=D ∧ graphLike B})
  apply Equiv.ofBijective f
  constructor
  · intro p t eq
    have eq' : graph D p=graph D t := congrArg Subtype.val eq
    funext w
    have mem : (w.val,p w)∈graph D t := eq' ▸ (mem_graph ..).2 ⟨w.property,rfl⟩
    exact ((mem_graph ..).1 mem).choose_spec.symm
  · rintro ⟨B,eq,like⟩
    have some (w : D) : ∃ a:F, (w.val,a)∈B := by
      have mem : w.val∈proj B := by rw [eq]; exact w.property
      obtain ⟨⟨x,a⟩,h,he⟩ := mem_image.mp (show w.val∈proj B from mem)
      exact ⟨a,(show x=w.val from he) ▸ h⟩
    let p : D → F := fun w => (some w).choose
    refine ⟨p,Subtype.ext ?_⟩
    change graph D p=B
    ext ⟨w,a⟩
    constructor
    · intro hw
      obtain ⟨h,ha⟩ := (mem_graph ..).1 hw
      exact ha ▸ (some ⟨w,h⟩).choose_spec
    · intro hw
      have h : w∈D := eq ▸ mem_image.mpr ⟨(w,a),hw,rfl⟩
      exact (mem_graph ..).2 ⟨h,like w _ _ (some ⟨w,h⟩).choose_spec hw⟩

end Green51MatchingProfiles

#print axioms Green51MatchingProfiles.F
#print axioms Green51MatchingProfiles.graphLike
#print axioms Green51MatchingProfiles.proj
#print axioms Green51MatchingProfiles.graph
#print axioms Green51MatchingProfiles.mem_graph
#print axioms Green51MatchingProfiles.graph_like
#print axioms Green51MatchingProfiles.graph_proj
#print axioms Green51MatchingProfiles.graphEquiv
