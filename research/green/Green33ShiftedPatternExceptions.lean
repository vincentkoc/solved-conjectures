import Green33FifthPatternAverage
import Green33SixTranslateResidues

/-! An incorrect certificate residue requires a fifth-power exception
or an off-pattern input at one of the three translated sites. -/
namespace Green33CrossDilation
open Finset
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

private theorem correct_bits (e k a b c:ℕ) (r:ℕ) (phase:2*k%3=r)
    (f:G→ℕ) (x y z:G) (xv:f x=a) (yv:f y=b) (zv:f z=c)
    (xa:a=r ∨ a=r+3) (yb:b=r ∨ b=r+3) (zc:c=r ∨ c=r+3) :
    prediction k e a b c%5 = residue e (k%15) (upperBit f r x) (upperBit f r y) (upperBit f r z) := by
  have bit (t:G) (h:f t=r ∨ f t=r+3):f t=r+3*(upperBit f r t).val:=by
    rcases h with eq|eq <;> simp [upperBit,eq]
  have xeq:=bit x (xv ▸ xa)
  have yeq:=bit y (yv ▸ yb)
  have zeq:=bit z (zv ▸ zc)
  have mod3:2*(k%15)%3=r:=by omega
  have mod5:(k%15)%5=k%5:=by omega
  have k5:((k%15:ℕ):ZMod 5)=(k:ZMod 5):=ZMod.val_injective 5 (by simpa only [ZMod.val_natCast] using mod5)
  simp only [residue,mod3];rw [←xeq,←yeq,←zeq,xv,yv,zv]
  unfold prediction
  have eq:((2*k*(k^2+e+3)+(4+3*(k+e))*b+a+c:ℕ):ZMod 5)=
      ((2*(k%15)*((k%15)^2+e+3)+(4+3*((k%15)+e))*b+a+c:ℕ):ZMod 5):=by
    push_cast;rw [k5]
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

theorem exception_union (f g:G→ℕ) (e:Fin 2) (k r:ℕ) (phase:2*k%3=r) (s:G):
    exceptionCount f g r e ⟨k%15,Nat.mod_lt _ (by decide)⟩ s ≤
      (univ.filter (fun z=>g z%5≠prediction k e (f (z-s)) (f z) (f (z+s))%5)).card+
        3*(univ.filter (fun z=>f z≠r ∧ f z≠r+3)).card := by
  let O:=univ.filter (fun z=>f z≠r ∧ f z≠r+3)
  let L:=O.image (fun z=>z+s)
  let R:=O.image (fun z=>z-s)
  let B:=univ.filter (fun z=>g z%5≠prediction k e (f (z-s)) (f z) (f (z+s))%5)
  have good (z:G) (h:z∉O):f z=r ∨ f z=r+3:=by
    by_cases eq:f z=r
    · exact Or.inl eq
    · exact Or.inr (by simpa [O,eq] using h)
  have inc:(univ.filter (fun z=>g z%5≠residue e (k%15) (upperBit f r (z-s)) (upperBit f r z)
      (upperBit f r (z+s))))⊆B∪O∪L∪R:=by
    intro z hz
    by_contra none
    simp only [mem_union,not_or] at none
    have left:z-s∉O:=fun h=>none.1.2 (mem_image.mpr ⟨_,h,sub_add_cancel ..⟩)
    have right:z+s∉O:=fun h=>none.2 (mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩)
    have spec:g z%5=prediction k e (f (z-s)) (f z) (f (z+s))%5:=by simpa [B] using none.1.1.1
    apply (mem_filter.mp hz).2
    exact spec.trans (correct_bits e k _ _ _ r phase f _ _ _ rfl rfl rfl (good _ left)
      (good _ none.1.1.2) (good _ right))
  have bc:=card_le_card inc
  have x:=card_union_le B O
  have y:=card_union_le (B∪O) L
  have z:=card_union_le (B∪O∪L) R
  have l:L.card≤O.card:=card_image_le
  have rr:R.card≤O.card:=card_image_le
  change _≤B.card+3*O.card
  dsimp only [exceptionCount]
  omega

#print axioms exception_union
end Green33CrossDilation
