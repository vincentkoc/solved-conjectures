import Green51PuncturedSubspace

/-! # Representing a punctured-subspace complement as a union of doubles -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51PunctureUnions

open Green51FibreGraphs

variable {X Y I : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
variable [Fintype X] [DecidableEq X] [DecidableEq Y]

def covers (B : I → Finset (X×Y)) := ∀ x y,(∃ i,(x,y) ∈ B i+B i) ↔ x ≠ 0 ∨ y = 0

def hits (f : I → X → Y) := ∀ h : X,h ≠ 0 → ∀ v : Y,∃ i x,f i x+f i (x+h)=v

noncomputable def graph (f : X → Y) : Finset (X×Y) := univ.image (fun x => (x,f x))

theorem graph_hits (f : I → X → Y) [Nonempty I] (h : hits f) :
    covers (fun i => graph (f i)) := by
  classical
  intro x y
  constructor
  · rintro ⟨i,mem⟩
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp mem
    obtain ⟨u,_,rfl⟩ := mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := mem_image.mp hb
    by_cases nx : x ≠ 0
    · exact Or.inl nx
    · have xx : x=0 := by simpa using nx
      have same : u=v := by
        apply add_right_cancel (b := v)
        exact ((congrArg Prod.fst eq).trans xx).trans (ZModModule.add_self v).symm
      exact Or.inr ((congrArg Prod.snd eq).symm.trans (by simp [same,ZModModule.add_self]))
  · intro target
    by_cases nx : x=0
    · subst x
      have yz : y=0 := target.resolve_left (not_not.mpr rfl)
      subst y
      let i := Classical.arbitrary I
      have z : ((0 : X),f i 0) ∈ graph (f i) := mem_image.mpr ⟨0,mem_univ _,rfl⟩
      exact ⟨i,mem_add.mpr ⟨_,z,_,z,Prod.ext (ZModModule.add_self _) (ZModModule.add_self _)⟩⟩
    · obtain ⟨i,u,rep⟩ := h x nx y
      exact ⟨i,mem_add.mpr ⟨(u,f i u),mem_image.mpr ⟨u,mem_univ _,rfl⟩,
        (u+x,f i (u+x)),mem_image.mpr ⟨_,mem_univ _,rfl⟩,
        Prod.ext (by change u+(u+x)=x;rw [←add_assoc,ZModModule.add_self,zero_add]) rep⟩⟩

theorem extend_roots (B : I → Finset (X×Y)) (cover : covers B) : ∃ f : I → X → Y,hits f := by
  classical
  have unique (i : I) (x : X) {a b : Y} (ha : (x,a) ∈ B i) (hb : (x,b) ∈ B i) : a=b := by
    have pair : (0,a+b) ∈ B i+B i := mem_add.mpr ⟨_,ha,_,hb,Prod.ext (ZModModule.add_self _) rfl⟩
    have zero : a+b=0 := ((cover 0 _).mp ⟨i,pair⟩).resolve_left (not_not.mpr rfl)
    exact add_right_cancel (zero.trans (ZModModule.add_self b).symm)
  let f (i : I) (x : X) : Y := if e : ∃ y,(x,y) ∈ B i then e.choose else 0
  have agree (i : I) (x : X) (y : Y) (mem : (x,y) ∈ B i) : f i x=y := by
    have e : ∃ z,(x,z) ∈ B i := ⟨y,mem⟩
    dsimp only [f];rw [dif_pos e];exact unique i x e.choose_spec mem
  refine ⟨f,?_⟩
  intro h nh v
  obtain ⟨i,witness⟩ := (cover h v).mpr (Or.inl nh)
  obtain ⟨⟨x,b⟩,hb,⟨z,c⟩,hc,eq⟩ := mem_add.mp witness
  have e : x+z=h := congrArg Prod.fst eq
  have xz : x+h=z := by rw [←e,←add_assoc,ZModModule.add_self,zero_add]
  exact ⟨i,x,by rw [xz,agree i x b hb,agree i z c hc];exact congrArg Prod.snd eq⟩

end Green51PunctureUnions

#print axioms Green51PunctureUnions.graph_hits
#print axioms Green51PunctureUnions.extend_roots
