import Green33TwoLineDirectionBudget

/-! Affine normal forms for the zero locus of a polynomial of degree at most two. -/

namespace Green33AffineSecants

variable {F : Type*} [Field F]

def Frame.identity : Frame F := ⟨1,0,0,1,0,0,by simp⟩

def Frame.thenFrame (M T : Frame F) : Frame F where
  a := T.a*M.a+T.b*M.c
  b := T.a*M.b+T.b*M.d
  c := T.c*M.a+T.d*M.c
  d := T.c*M.b+T.d*M.d
  x := T.a*M.x+T.b*M.y+T.x
  y := T.c*M.x+T.d*M.y+T.y
  invertible := by
    convert mul_ne_zero T.invertible M.invertible using 1
    ring

@[simp] theorem Frame.identity_act (z : F×F) : (Frame.identity : Frame F).act z=z := by
  ext <;> simp [Frame.identity,Frame.act]

theorem Frame.then_act (M T : Frame F) (z : F×F) :
    (M.thenFrame T).act z=T.act (M.act z) := by
  ext <;> simp only [Frame.thenFrame,Frame.act] <;> ring

/-- The six coefficients of an affine quadratic equation. -/
structure Equation (F : Type*) where
  xx : F
  xy : F
  yy : F
  x : F
  y : F
  c : F

def Equation.eval (Q : Equation F) (z : F×F) :=
  Q.xx*z.1^2+Q.xy*z.1*z.2+Q.yy*z.2^2+Q.x*z.1+Q.y*z.2+Q.c

def Equation.Nonzero (Q : Equation F) : Prop :=
  Q.xx≠0 ∨ Q.xy≠0 ∨ Q.yy≠0 ∨ Q.x≠0 ∨ Q.y≠0 ∨ Q.c≠0

/-- A containing normal form in invertible affine coordinates. -/
inductive Model (S : F×F → Prop) : Prop
  | lines (M : Frame F) (L K : Line F)
      (mem : ∀ z, S z → L.contains (M.act z) ∨ K.contains (M.act z))
  | parabola (M : Frame F) (mem : ∀ z, S z → (M.act z).2=(M.act z).1^2)
  | hyperbola (M : Frame F) (mem : ∀ z, S z → (M.act z).1*(M.act z).2=1)
  | ellipse (M : Frame F) (D : F) (nonsquare : ∀ t : F, t^2≠D)
      (mem : ∀ z, S z → (M.act z).1^2-D*(M.act z).2^2=1)

theorem Model.pull {S T : F×F → Prop} (M : Frame F) (h : ∀ z, S z → T (M.act z))
    (normal : Model T) : Model S := by
  cases normal with
  | lines A L K mem =>
    exact .lines (M.thenFrame A) L K (fun z hz => by rw [Frame.then_act]; exact mem _ (h z hz))
  | parabola A mem =>
    exact .parabola (M.thenFrame A) (fun z hz => by rw [Frame.then_act]; exact mem _ (h z hz))
  | hyperbola A mem =>
    exact .hyperbola (M.thenFrame A) (fun z hz => by rw [Frame.then_act]; exact mem _ (h z hz))
  | ellipse A D ns mem =>
    exact .ellipse (M.thenFrame A) D ns (fun z hz => by rw [Frame.then_act]; exact mem _ (h z hz))

/-- A subset contained in one vertical line or in the empty locus is a two-line case. -/
theorem vertical_model {S : F×F → Prop} (r s : F) (h : ∀ z, S z → z.1=r ∨ z.1=s) :
    Model S := by
  let line (t : F) : Line F := ⟨1,0,t,Or.inl one_ne_zero⟩
  apply Model.lines Frame.identity (line r) (line s)
  intro z hz
  simpa [line,Line.contains] using h z hz

end Green33AffineSecants

#print axioms Green33AffineSecants.Frame.then_act
#print axioms Green33AffineSecants.Model.pull
