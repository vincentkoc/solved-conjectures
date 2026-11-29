import Green53ErasedDirectionModel

/-! # Lift an erased type while retaining every new one-fibre -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
open scoped Classical Pointwise
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V U W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]

def lift_kept (K : Set W) : Set (F × W) := {p | p.1=1 ∨ p.2∈K}

def lift_missing (K : Set W) : {p // p∉lift_kept K} ≃ {y // y∉K} where
  toFun x := ⟨x.val.2,fun hy => x.property (Or.inr hy)⟩
  invFun y := ⟨(0,y.val),fun h => h.elim zero_ne_one y.property⟩
  left_inv p := by
    apply Subtype.ext
    change ((0:F),p.val.2)=p.val
    refine Prod.ext ?_ rfl
    rcases (show ∀ c : F,c=0 ∨ c=1 from by decide) p.val.1 with h|h
    · exact h.symm
    · exact (p.property (Or.inl h)).elim
  right_inv _ := rfl

theorem lift_hit (f : U → W) (K : Set W) (a : F) (b : W) (h : U) :
    (a,b,h)∈selected_doubles (selector_map f) (lift_kept K) ↔
      a=0 ∧ h∈selected_doubles f K ∧ b∈derivative_values f h := by
  constructor
  · intro hit
    have one := (selector_one_double f 0 b a h).mp (hit (1,0) (Or.inl rfl))
    exact ⟨one.1,fun y hy => ((selector_zero_double f y b a h).mp (hit (0,y) (Or.inr hy))).2,one.2⟩
  · rintro ⟨rfl,old,dx⟩ ⟨c,y⟩ hy
    rcases (show ∀ x : F,x=0 ∨ x=1 from by decide) c with rfl|rfl
    · exact (selector_zero_double f y b 0 h).mpr ⟨rfl,old y (hy.resolve_left zero_ne_one)⟩
    · exact (selector_one_double f y b 0 h).mpr ⟨rfl,dx⟩

theorem lift_shape (E : ErasureModel I V U W) :
    selected_doubles (selector_map E.value) (lift_kept E.kept) =
      lifted_parameters E '' column_cone (Option I) V := by
  ext p
  rcases p with ⟨a,b,h⟩
  rw [lift_hit,E.shape]
  constructor
  · rintro ⟨rfl,⟨v,cv,rfl⟩,dx⟩
    rw [E.derivative v cv] at dx
    have lift (c : V) (hc : c=0 ∨ c=v.1) (hb : E.tag c=b) :
        (0,b,E.encode v)∈lifted_parameters E '' column_cone (Option I) V := by
      let p : V × (Option I → V) := (v.1,fun i => i.elim c v.2)
      refine ⟨p,?_,?_⟩
      · rintro (_|i)
        · exact hc
        · exact cv i
      · exact Prod.ext rfl (Prod.ext hb rfl)
    rcases dx with hz|hv
    · exact lift 0 (Or.inl rfl) (E.tag.map_zero.trans hz.symm)
    · exact lift v.1 (Or.inr rfl) hv.symm
  · rintro ⟨p,cp,e⟩
    let v : V × (I → V) := (p.1,fun i => p.2 (some i))
    have cv : v∈column_cone I V := fun i => cp (some i)
    have ha : (0:F)=a := congrArg Prod.fst e
    have hb : E.tag (p.2 none)=b := congrArg (fun x : F × (W × U) => x.2.1) e
    have hh : E.encode v=h := congrArg (fun x : F × (W × U) => x.2.2) e
    refine ⟨ha.symm,⟨v,cv,hh⟩,?_⟩
    rw [← hh,E.derivative v cv,← hb]
    rcases cp none with hz|hv
    · simp [hz]
    · simp [hv,v]

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.lift_kept
#print axioms Green53ErasedGeometry.lift_missing
#print axioms Green53ErasedGeometry.lift_hit
#print axioms Green53ErasedGeometry.lift_shape
