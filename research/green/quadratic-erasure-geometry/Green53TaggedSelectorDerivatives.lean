import Green53ErasedDirectionModel
import Green53ConeVerticalDirections

/-! # A two-valued derivative remains two-valued under the selector extension -/

open scoped Pointwise

open Green53QuadraticProfiles
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V U W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]

theorem selector_difference (f : U → W) (a : F) (t b : W) (x h : U) :
    selector_map f (a,t,x) + selector_map f ((a,t,x)+(0,b,h)) =
      (0,(f x+f (x+h))+a • b) := by
  refine Prod.ext (by simp [selector_map,ZModModule.add_self]) ?_
  change (f x+a • t)+(f (x+h)+(a+0) • (t+b))=_
  rw [add_zero,smul_add]
  calc
    _ = ((f x + f (x+h)) + a • b) + (a • t + a • t) := by ac_rfl
    _ = _ := by rw [ZModModule.add_self,add_zero]

theorem lift_derivative (E : ErasureModel I V U W) (p : V × (Option I → V))
    (cp : p∈column_cone (Option I) V) :
    derivative_values (selector_map E.value) (lifted_parameters E p)={0,(0,E.tag p.1)} := by
  let q : V × (I → V) := (p.1,fun i => p.2 (some i))
  have cq : q∈column_cone I V := fun i => cp (some i)
  have rng := E.derivative q cq
  let v := E.tag p.1
  let b := E.tag (p.2 none)
  have hb : b=0 ∨ b=v := by
    rcases cp none with e|e
    · exact Or.inl ((congrArg E.tag e).trans E.tag.map_zero)
    · exact Or.inr (congrArg E.tag e)
  change derivative_values (selector_map E.value) (0,b,E.encode q)={0,(0,v)}
  ext z
  constructor
  · rintro ⟨⟨a,t,x⟩,hz⟩
    change selector_map E.value (a,t,x) + selector_map E.value ((a,t,x)+(0,b,E.encode q))=z at hz
    rw [selector_difference] at hz
    subst z
    have dx : E.value x+E.value (x+E.encode q)∈derivative_values E.value (E.encode q) := ⟨x,rfl⟩
    rw [rng] at dx
    have scalar : a • b=0 ∨ a • b=v := by
      rcases (show ∀ a : F,a=0 ∨ a=1 from by decide) a with rfl|rfl
      · simp
      · simpa using hb
    rcases two_values_add _ _ v dx scalar with e|e <;> simp [e]
  · intro hz
    have sur (w : W) (h : w=0 ∨ w=v) :
        (0,w)∈derivative_values (selector_map E.value) (0,b,E.encode q) := by
      have mem : w∈derivative_values E.value (E.encode q) := by rw [rng];exact h
      obtain ⟨x,hx⟩ := mem
      refine ⟨(0,0,x),?_⟩
      change selector_map E.value (0,0,x) + selector_map E.value ((0,0,x)+(0,b,E.encode q))=(0,w)
      change E.value x+E.value (x+E.encode q)=w at hx
      rw [selector_difference,hx,zero_smul,add_zero]
    rcases hz with e|e
    · rw [e];exact sur 0 (Or.inl rfl)
    · rw [e];exact sur v (Or.inr rfl)

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.selector_difference
#print axioms Green53ErasedGeometry.lift_derivative
