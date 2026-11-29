import Green33RuzsaRowCounts

/-! A mixed sum away from its center determines both graph parameters.
The two nonsquare tests exclude every sum internal to either graph. -/
namespace Green33RuzsaRows
open Finset
open scoped Pointwise

abbrev Space (F : Type*) [Field F] := Additive Fˣ × F

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

def point (x : Fˣ) : Space F := (Additive.ofMul x,(x:F))
def base (F : Type*) [Field F] [Fintype F] [DecidableEq F] : Finset (Space F) :=
  univ.image point
def center (w : Fˣ) (v : F) : Space F := (Additive.ofMul w,v)
def reflected (w : Fˣ) (v : F) : Finset (Space F) := univ.image (fun y => center w v-point y)
def mixed (w : Fˣ) (v : F) (x y : Fˣ) := center w v+point x-point y

private def disc (z : Space F) : F := z.2^2-4*(z.1.toMul:F)

private theorem self_square {z : Space F} (hz : z∈base F+base F) : IsSquare (disc z) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨t,_,rfl⟩ := mem_image.mp hb
  refine ⟨(u:F)-t,?_⟩
  change ((u:F)+t)^2-4*((u:F)*t)=_
  ring

private theorem mirror_square {w : Fˣ} {v : F} {z : Space F}
    (hz : z∈reflected w v+reflected w v) : IsSquare (disc (center w v+center w v-z)) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hz
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha
  obtain ⟨s,_,rfl⟩ := mem_image.mp hb
  have h : center w v+center w v-(center w v-point u+(center w v-point s))=point u+point s := by abel
  rw [h]
  exact self_square (add_mem_add (mem_image_of_mem point (mem_univ u)) (mem_image_of_mem point (mem_univ s)))

omit [Fintype F] [DecidableEq F] in
private theorem mixed_disc (w : Fˣ) (v : F) (x y : Fˣ) :
    disc (mixed w v x y)=(v+x-y)^2-4*((w:F)*x/y) := by
  change (v+(x:F)-y)^2-4*((w*x/y:Fˣ):F)=_
  simp

omit [Fintype F] [DecidableEq F] in
/-- Distinct parameters give a uniquely determined ordered mixed pair. -/
theorem mixed_unique {w : Fˣ} {v : F} {x y r s : Fˣ} (xy : x≠y)
    (eq : mixed w v x y=mixed w v r s) : x=r ∧ y=s := by
  have sm := congrArg Prod.snd eq
  change v+(x:F)-y=v+(r:F)-s at sm
  have pm := congrArg (fun z : Space F => (z.1.toMul:F)) eq
  change ((w*x/y:Fˣ):F)=((w*r/s:Fˣ):F) at pm
  simp only [Units.val_div_eq_div_val,Units.val_mul] at pm
  field_simp [y.ne_zero,s.ne_zero] at pm
  have cross : (x:F)*s=(r:F)*y := by linear_combination pm
  have factor : ((x:F)-y)*((s:F)-y)=0 := by linear_combination cross-(y:F)*sm
  have same := (mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr (fun h => xy (Units.ext h)))
  have sy := sub_eq_zero.mp same
  exact ⟨Units.ext (by linear_combination sm-sy),Units.ext sy.symm⟩

/-- A partner counted by the character estimate occurs in neither pure sumset. -/
theorem mixed_only {p : ℕ} [Fact p.Prime] (w x y : (ZMod p)ˣ) (v : ZMod p)
    (partner : (y:ZMod p)∈partners (w:ZMod p) v (x:ZMod p)) :
    x≠y ∧ mixed w v x y∉base (ZMod p)+base (ZMod p) ∧
      mixed w v x y∉reflected w v+reflected w v := by
  obtain ⟨hp,hq,ne⟩ := (mem_filter.mp partner).2
  refine ⟨fun h => ne (congrArg Units.val h.symm),?_,?_⟩
  · intro pure
    apply quadraticChar_neg_one_iff_not_isSquare.mp hp
    have sq := self_square pure
    rw [mixed_disc] at sq
    have e : (firstPoly (w:ZMod p) v x).eval (y:ZMod p)=
        (y:ZMod p)^2*((v+x-y)^2-4*((w:ZMod p)*x/y)) := by
      simp [firstPoly,firstTail]
      field_simp [y.ne_zero]
    rw [e]
    exact (show IsSquare ((y:ZMod p)^2) from ⟨(y:ZMod p),pow_two _⟩).mul sq
  · intro pure
    apply quadraticChar_neg_one_iff_not_isSquare.mp hq
    have sq := mirror_square pure
    have eq : center w v+center w v-mixed w v x y=mixed w v y x := by unfold mixed;abel
    rw [eq,mixed_disc] at sq
    convert sq using 1
    simp [secondPoly]
    ring

#print axioms mixed_unique
#print axioms mixed_only
end Green33RuzsaRows
