import Green51SumsetFibres

/-! # Independent selections on one, two, or three binary directions -/

open scoped Pointwise

namespace Green51DirectionCounts

variable {I G U W : Type*} [AddCommGroup G] [AddCommGroup U] [AddCommGroup W]

def Avoid (a : I → G) (f : G → Bool) : Prop :=
  ∀ i x, f x = true → f (x + a i) = false

abbrev Masks (a : I → G) := {f : G → Bool // Avoid a f}

instance decidableAvoid [Fintype I] [Fintype G] (a : I → G) (f : G → Bool) :
    Decidable (Avoid a f) := by unfold Avoid; infer_instance

def chart_masks (a : I → U) (e : G ≃+ W × U) (b : I → G)
    (base : ∀ i, e (b i) = (0, a i)) : Masks b ≃ (W → Masks a) where
  toFun f w := ⟨fun u => f.1 (e.symm (w,u)), by
    intro i u hu
    have h := f.property i (e.symm (w,u)) hu
    have add : e.symm (w,u+a i) = e.symm (w,u) + b i := by
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply, base]
      exact Prod.ext (add_zero _).symm rfl
    simpa only [add] using h⟩
  invFun rows := ⟨fun x => (rows (e x).1).1 (e x).2, by
    intro i x hx
    have h := (rows (e x).1).property i (e x).2 hx
    simpa only [map_add, base, Prod.fst_add, add_zero, Prod.snd_add] using h⟩
  left_inv f := by ext x; simp
  right_inv rows := by funext w; apply Subtype.ext; funext u; simp

theorem chart_count [Fintype I] [Fintype U] [Fintype W] [Fintype G]
    [DecidableEq U] [DecidableEq W] [DecidableEq G]
    (a : I → U) (e : G ≃+ W × U) (b : I → G) (base : ∀ i, e (b i) = (0,a i)) :
    Fintype.card (Masks b) = Fintype.card (Masks a) ^ Fintype.card W := by
  rw [Fintype.card_congr (chart_masks a e b base), Fintype.card_fun]

abbrev F := ZMod 2
def one : Fin 1 → F := fun _ => 1
def two : Fin 2 → F × F := ![(1,0),(0,1)]
def three : Fin 3 → F × F × F := ![(1,0,0),(0,1,0),(0,0,1)]
def triangle : Fin 3 → F × F := ![(1,0),(0,1),(1,1)]

theorem small_counts : Fintype.card (Masks one) = 3 ∧ Fintype.card (Masks two) = 7 ∧
    Fintype.card (Masks three) = 35 ∧ Fintype.card (Masks triangle) = 5 := by decide +kernel

end Green51DirectionCounts

#print axioms Green51DirectionCounts.Avoid
#print axioms Green51DirectionCounts.Masks
#print axioms Green51DirectionCounts.decidableAvoid
#print axioms Green51DirectionCounts.chart_masks
#print axioms Green51DirectionCounts.chart_count
#print axioms Green51DirectionCounts.F
#print axioms Green51DirectionCounts.one
#print axioms Green51DirectionCounts.two
#print axioms Green51DirectionCounts.three
#print axioms Green51DirectionCounts.triangle
#print axioms Green51DirectionCounts.small_counts
