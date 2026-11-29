import Green53LiftedErasureShape
import Green53TaggedSelectorDerivatives

/-! # Deleting one selector half gives the first column of the model -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Pointwise
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {V U : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]

def base_kept (V : Type*) : Set (F × V) := {p | p.1=0}

def base_missing : {p : F × V // p∉base_kept V} ≃ V where
  toFun p := p.val.2
  invFun v := ⟨(1,v),one_ne_zero⟩
  left_inv p := by
    apply Subtype.ext
    change ((1:F),p.val.2)=p.val
    refine Prod.ext ?_ rfl
    rcases (show ∀ x : F,x=0 ∨ x=1 from by decide) p.val.1 with h|h
    · exact (p.property h).elim
    · exact h.symm
  right_inv _ := rfl

def base_parameters : (V × (Fin 0 → V)) →ₗ[F] (F × (V × U)) :=
  (LinearMap.inr F F (V × U)).comp ((LinearMap.inl F V U).comp (LinearMap.fst F V _))

theorem base_shape [Fintype U] [Fintype V] (E : BalancedModel U V) :
    selected_doubles (selector_map E.value) (base_kept V) =
      (base_parameters (U:=U) (V:=V)) '' column_cone (Fin 0) V := by
  ext p
  rcases p with ⟨a,b,h⟩
  constructor
  · intro hit
    have choice (v : V) := (selector_zero_double E.value v b a h).mp (hit (0,v) rfl)
    have all : h ∈ ⋂ y,cell E.value y + cell E.value y := Set.mem_iInter.mpr (fun v => (choice v).2)
    rw [show (⋂ y,cell E.value y + cell E.value y)=common_directions E.value from
      shared_doubles _ (uniform_surjective _ E.balanced)] at all
    have h0 := E.trivial all
    have a0 := (choice 0).1
    exact ⟨(b,0),fun i => i.elim0,by change ((0:F),b,(0:U))=(a,b,h);rw [a0,show h=0 from h0]⟩
  · rintro ⟨p,_,e⟩ y hy
    obtain ⟨c,v⟩ := y
    change c=0 at hy
    subst c
    apply (selector_zero_double E.value v b a h).mpr
    have ha : (0:F)=a := congrArg Prod.fst e
    have hh : (0:U)=h := congrArg (fun z : F × (V × U) => z.2.2) e
    exact ⟨ha.symm,hh ▸ zero_difference E.value (uniform_surjective _ E.balanced) Set.univ v (Set.mem_univ _)⟩

theorem base_values (f : U → V) (p : V × (Fin 0 → V)) :
    derivative_values (selector_map f) ((base_parameters (U:=U)) p)={0,(0,p.1)} := by
  ext z
  constructor
  · rintro ⟨⟨a,t,x⟩,hz⟩
    change selector_map f (a,t,x)+selector_map f ((a,t,x)+(0,p.1,0))=z at hz
    rw [selector_difference,add_zero,ZModModule.add_self,zero_add] at hz
    subst z
    rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) a with rfl|rfl <;> simp
  · intro hz
    have mem (a : F) : (0,a • p.1)∈derivative_values (selector_map f) ((base_parameters (U:=U)) p) := by
      refine ⟨(a,0,0),?_⟩
      change selector_map f (a,0,0)+selector_map f ((a,0,0)+(0,p.1,0))=_
      rw [selector_difference,add_zero,ZModModule.add_self,zero_add]
    rcases hz with e|e
    · rw [e];change ((0:F),(0:V))∈_;simpa using mem 0
    · rw [e];simpa using mem 1

noncomputable def first_erasure [Fintype U] [Fintype V] (E : BalancedModel U V) :
    ErasureModel (Fin 0) V (F × (V × U)) (F × V) where
  toBalancedModel := extend_balanced E
  kept := base_kept V
  missing := base_missing
  encode := base_parameters
  unique := fun _ _ h => Prod.ext (congrArg (fun z : F × (V × U) => z.2.1) h) (Subsingleton.elim ..)
  tag := LinearMap.inr F F V
  faithful := fun _ _ h => congrArg Prod.snd h
  shape := base_shape E
  derivative := fun p _ => base_values E.value p

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.base_kept
#print axioms Green53ErasedGeometry.base_missing
#print axioms Green53ErasedGeometry.base_parameters
#print axioms Green53ErasedGeometry.base_shape
#print axioms Green53ErasedGeometry.base_values
#print axioms Green53ErasedGeometry.first_erasure
