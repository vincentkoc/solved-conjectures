import Green97TranslationFibres

/-! Quotient boards and independently chosen offsets parametrize all boards of a given slope. -/

namespace Green97TranslationFibres

variable {G H Q : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup Q]

/-- The column, descending-diagonal and ascending-diagonal maps are injective. -/
def Board {A : Type*} [AddCommGroup A] (f : A → A) : Prop :=
  Function.Injective f ∧ Function.Injective (fun x ↦ f x - x) ∧
    Function.Injective (fun x ↦ f x + x)

namespace Chart

variable (C : Chart G H Q) (a : H →+ H)

noncomputable def assemble (g : Q → Q) (b : Q → H) (x : G) : G :=
  C.sec (g (C.proj x)) + C.inc (b (C.proj x) + a (C.fibre x))

theorem assemble_respects (g : Q → Q) (b : Q → H) : C.Respects a (C.assemble a g b) := by
  intro x t
  simp only [assemble, map_add, C.proj_inc, add_zero, C.fibre_shift]
  abel

theorem assemble_base (g : Q → Q) (b : Q → H) : C.baseMap (C.assemble a g b) = g := by
  funext q
  simp only [baseMap, assemble, C.proj_sec, C.proj_pair]

theorem fibre_sec (q : Q) : C.fibre (C.sec q) = 0 := by
  simpa only [map_zero, add_zero] using C.fibre_pair q 0

theorem assemble_offset (g : Q → Q) (b : Q → H) (q : Q) :
    C.fibre (C.assemble a g b (C.sec q)) = b q := by
  simp [assemble, C.proj_sec, C.fibre_sec, C.fibre_pair]

theorem assemble_recover {f : G → G} (hf : C.Respects a f) :
    C.assemble a (C.baseMap f) (fun q ↦ C.fibre (f (C.sec q))) = f := by
  funext x
  unfold assemble baseMap
  rw [map_add, ← add_assoc, C.reconstruct, ← hf, C.reconstruct]

theorem respects_sub {f : G → G} (hf : C.Respects a f) :
    C.Respects (a - AddMonoidHom.id H) (fun x ↦ f x - x) := by
  intro x t
  change f (x + C.inc t) - (x + C.inc t) = f x - x + C.inc (a t - t)
  rw [hf, map_sub]
  abel

theorem respects_add {f : G → G} (hf : C.Respects a f) :
    C.Respects (a + AddMonoidHom.id H) (fun x ↦ f x + x) := by
  intro x t
  change f (x + C.inc t) + (x + C.inc t) = f x + x + C.inc (a t + t)
  rw [hf, map_add]
  abel

theorem board_iff [Finite H] {f : G → G} (hf : C.Respects a f) :
    Board f ↔ Board (C.baseMap f) ∧ Board a := by
  have hs : C.baseMap (fun x ↦ f x - x) = fun q ↦ C.baseMap f q - q := by
    funext q; simp [baseMap, C.proj_sec]
  have hp : C.baseMap (fun x ↦ f x + x) = fun q ↦ C.baseMap f q + q := by
    funext q; simp [baseMap, C.proj_sec]
  unfold Board
  rw [C.injective_iff hf, C.injective_iff (C.respects_sub a hf),
    C.injective_iff (C.respects_add a hf), hs, hp]
  change (_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _) ↔ _
  tauto

/-- Each quotient queen board lifts once for each choice of one fibre offset per quotient row. -/
noncomputable def boardEquiv [Finite H] (ha : Board a) :
    {f : G → G // Board f ∧ C.Respects a f} ≃ {g : Q → Q // Board g} × (Q → H) where
  toFun F := (⟨C.baseMap F.val, ((C.board_iff a F.property.2).mp F.property.1).1⟩,
    fun q ↦ C.fibre (F.val (C.sec q)))
  invFun p := ⟨C.assemble a p.1.val p.2, by
    have hr := C.assemble_respects a p.1.val p.2
    exact ⟨(C.board_iff a hr).mpr ⟨by rw [C.assemble_base]; exact p.1.property, ha⟩, hr⟩⟩
  left_inv F := Subtype.ext (C.assemble_recover a F.property.2)
  right_inv p := by
    apply Prod.ext
    · exact Subtype.ext (C.assemble_base a _ _)
    · exact funext (C.assemble_offset a _ _)

end Chart
end Green97TranslationFibres
