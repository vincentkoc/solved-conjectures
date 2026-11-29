import Green33LargeOrderOverlap
import Green33ParitySlideCoordinates

/-! Overlap at every offset in the two parity sumsets of an ordinary
cyclic two-basis. No reflection or representation cap is required. -/
namespace Green33DifferenceMixing
open Finset Green33Primitive Green33ReflectedLayers Green33SingerBlockingLayers Green33ParitySlides
open scoped Classical Pointwise

theorem even_coordinates {v:ℕ+} (A C:Finset (ZMod v)):
    cosetLayer (doubleHom v) 0 (split A C)=A := by
  ext x
  simp only [cosetLayer,mem_filter,mem_univ,true_and,zero_add,split,mem_union,mem_image]
  constructor
  · rintro (⟨a,ha,eq⟩|⟨c,_,eq⟩)
    · exact ((double_coordinates v 0).1 eq) ▸ ha
    exact False.elim ((double_coordinates v c).2.1 x eq.symm)
  intro hx;exact Or.inl ⟨x,hx,rfl⟩

theorem odd_coordinates {v:ℕ+} (A C:Finset (ZMod v)):
    cosetLayer (doubleHom v) 1 (split A C)=C := by
  ext x
  simp only [cosetLayer,mem_filter,mem_univ,true_and,split,mem_union,mem_image]
  constructor
  · rintro (⟨a,_,eq⟩|⟨c,hc,eq⟩)
    · exact False.elim ((double_coordinates v x).2.1 a eq)
    exact ((double_coordinates v 0).1 (add_left_cancel eq)) ▸ hc
  intro hx;exact Or.inr ⟨x,hx,rfl⟩

theorem canonical_split {v:ℕ+} (D:Finset (ZMod (2*v.val))) :
    split (cosetLayer (doubleHom v) 0 D) (cosetLayer (doubleHom v) 1 D)=D := by
  obtain ⟨A,C,rfl⟩:=exists_split D
  rw [even_coordinates,odd_coordinates]

/-- At each offset of long additive order, the entire complement of
the even self-sum support is charged to overlap at this offset. -/
theorem parity_offset_bound {v:ℕ+} (A C:Finset (ZMod v)) (full:split A C+split A C=univ)
    (B:ℕ) (budget:(A.card+C.card)^2+2*(A.card+C.card)≤4*v.val+B)
    (t:ZMod v) (L:ℕ) (long:L+1≤addOrderOf t)
    (size:B*v.val<A.card^2*(L+1)+B*(L+1)) :
    v.val≤(A+A).card+2*L*((t +ᵥ (A+A))∩((1:ZMod v) +ᵥ (C+C))).card := by
  let D:=split A C
  let f:=doubleHom v
  let π:=AddMonoidHom.id (ZMod v)
  let σ:ZMod v→+ZMod v:= -π
  let W:Finset (ZMod v):=(1:ZMod v) +ᵥ (C+C)
  have inj:Function.Injective f:=(double_coordinates v 0).1
  have surj:Function.Surjective σ:=fun z=>⟨-z,neg_neg z⟩
  have fit:D.card^2+2*D.card≤2*Fintype.card (ZMod (2*v.val))+B:=by
    dsimp only [D];rw [split_card,ZMod.card];omega
  have coord:cosetLayer f 0 D=A:=even_coordinates A C
  have diff: (A.image π-A.image σ)=A+A:=by
    change A.image id-A.image Neg.neg=A+A
    rw [Finset.image_id,image_neg_eq_neg,sub_neg_eq_add]
  have yes:W∪(A+A)=univ:=by
    have h:=(full_layers A C full).2
    simpa only [W,union_comm,singleton_add] using h
  have H:=projected_large_order_overlap D full B fit f f inj inj 0 0 π σ Function.surjective_id surj
    (-t) t L (by simpa using long) (by rw [coord,ZMod.card,←sq];exact size) W
  have cover:W∪((-t+t) +ᵥ ((cosetLayer f 0 D).image π-(cosetLayer f 0 D).image σ))=univ:=by
    rw [coord,diff,neg_add_cancel,zero_vadd];exact yes
  simpa only [coord,diff,ZMod.card] using H cover


/-- Optimize the finite segment length. The only exception is a shift
of order at most v B / (|A|²+B). -/
theorem parity_offset_tradeoff {v:ℕ+} (A C:Finset (ZMod v)) (full:split A C+split A C=univ)
    (B:ℕ) (budget:(A.card+C.card)^2+2*(A.card+C.card)≤4*v.val+B)
    (t:ZMod v) (long:B*v.val<(A.card^2+B)*addOrderOf t) :
    v.val*(A.card^2+B)≤(A+A).card*(A.card^2+B)+
      2*v.val*B*((t +ᵥ (A+A))∩((1:ZMod v) +ᵥ (C+C))).card := by
  let D:=A.card^2+B
  let L:=B*v.val/D
  let I:=((t +ᵥ (A+A))∩((1:ZMod v) +ᵥ (C+C))).card
  have pos:0<D:=by
    change _<D*addOrderOf t at long
    by_contra! z
    rw [Nat.le_zero.mp z,zero_mul] at long;omega
  change B*v.val<D*addOrderOf t at long
  have short:L<addOrderOf t:=(Nat.div_lt_iff_lt_mul pos).mpr ((Nat.mul_comm D (addOrderOf t)) ▸ long)
  have size:B*v.val<A.card^2*(L+1)+B*(L+1):=by
    rw [←Nat.add_mul]
    change B*v.val<D*(L+1)
    rw [Nat.mul_comm D]
    exact (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self L)
  have h:=parity_offset_bound A C full B budget t L (by omega) size
  have cost:L*D≤B*v.val:=Nat.div_mul_le_self ..
  change v.val≤(A+A).card+2*L*I at h
  change v.val*D≤(A+A).card*D+2*v.val*B*I
  calc
    _≤((A+A).card+2*L*I)*D:=Nat.mul_le_mul_right _ h
    _=(A+A).card*D+2*(L*D)*I:=by ring
    _≤(A+A).card*D+2*(B*v.val)*I:=by gcongr
    _=_:=by ring

#print axioms parity_offset_tradeoff
#print axioms even_coordinates
#print axioms odd_coordinates
#print axioms canonical_split
#print axioms parity_offset_bound
end Green33DifferenceMixing
