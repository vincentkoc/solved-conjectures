import Erdos722CompletedAffinePencil

/-! Translation removes the image of zero in a permutation preserving the
affine line structure. -/
namespace Erdos722.SublinePencils
variable {K : Type*} [Field K]
noncomputable section

def translate (t : K) : Equiv.Perm K where
  toFun x := x+t
  invFun x := x-t
  left_inv x := add_sub_cancel_right x t
  right_inv x := sub_add_cancel x t

theorem translate_lines (E : Subfield K) (t : K) : preservesLines E (translate t) := by
  intro x y z
  change (∃ a : E,z=x+(a:K)*(y-x)) ↔ ∃ a : E,z+t=x+t+(a:K)*((y+t)-(x+t))
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,by linear_combination ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a,by linear_combination ha⟩

theorem lines_trans {E : Subfield K} {f g : Equiv.Perm K}
    (hf : preservesLines E f) (hg : preservesLines E g) : preservesLines E (f.trans g) :=
  fun x y z ↦ (hf x y z).trans (hg (f x) (f y) (f z))

def translatedOrigin {E : Subfield K} (z : K × {f : K ≃+ K // preservesLines E f.toEquiv}) :
    {f : Equiv.Perm K // preservesLines E f} :=
  ⟨z.2.val.toEquiv.trans (translate z.1),lines_trans z.2.property (translate_lines _ _)⟩

theorem translated_origin_bijective {E : Subfield K} (ep : E≠⊤) (c : E) (c0 : c≠0) (c1 : c≠1) :
    Function.Bijective (translatedOrigin (E:=E)) := by
  constructor
  · rintro ⟨a,⟨f,hf⟩⟩ ⟨b,⟨g,hg⟩⟩ he
    have eq (x : K) : f x+a=g x+b := congrArg (fun w ↦ w.val x) he
    have ab : a=b := by simpa using eq 0
    subst b
    have eg : f=g := AddEquiv.ext fun x ↦ add_right_cancel (eq x)
    subst g
    rfl
  · rintro ⟨f,hf⟩
    let g := f.trans (translate (-(f 0)))
    have g0 : g 0=0 := add_neg_cancel _
    have hg := lines_trans hf (translate_lines E (-(f 0)))
    let L : K ≃+ K := { toEquiv:=g,map_add':=normalized_add ep c c0 c1 hg g0 }
    refine ⟨(f 0,⟨L,hg⟩),Subtype.ext (Equiv.ext fun x ↦ ?_)⟩
    change f x+ -(f 0)+f 0=f x
    simp

#print axioms translate
#print axioms translate_lines
#print axioms lines_trans
#print axioms translatedOrigin
#print axioms translated_origin_bijective
end
end Erdos722.SublinePencils
