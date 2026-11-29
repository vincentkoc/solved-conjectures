import Green33ProjectionCollisionChains

/-! Injective reconstruction of the four vertices used in Katz–Tao, Section 3. -/

namespace Green33Projection

noncomputable section
open scoped Classical

namespace Chain

variable {X Y Z W : Type*} {f : X → Y} {g : X → Z} {h : X → W}

abbrev start (t : Chain f g h) : X := t.2.1.2.val
abbrev left (t : Chain f g h) : X := t.2.1.1.val
abbrev right (t : Chain f g h) : X := t.2.2.1.val
abbrev finish (t : Chain f g h) : X := t.2.2.2.val

theorem vertices_determine {t u : Chain f g h}
    (h0 : start t = start u) (h1 : left t = left u)
    (h2 : right t = right u) (h3 : finish t = finish u) : t = u := by
  obtain ⟨z, ⟨⟨⟨i,hi⟩, ⟨x,hx⟩⟩, ⟨⟨j,hj⟩, ⟨y,hy⟩⟩⟩⟩ := t
  obtain ⟨z', ⟨⟨⟨i',hi'⟩, ⟨x',hx'⟩⟩, ⟨⟨j',hj'⟩, ⟨y',hy'⟩⟩⟩⟩ := u
  change x = x' at h0
  change i = i' at h1
  change j = j' at h2
  change y = y' at h3
  subst x'; subst i'; subst j'; subst y'; subst z'; subst z
  rfl

end Chain

variable {G : Type*} [AddCommGroup G] {A B C : Finset G}

abbrev Neighbor (r : A → B → Prop) (a : A) := {b : B // r a b}
abbrev Fan (r : A → B → Prop) := Σ a : A, Neighbor r a × Neighbor r a

namespace Fan

variable {r : A → B → Prop}

abbrev a (v : Fan r) : A := v.1
abbrev b (v : Fan r) : B := v.2.1.val
abbrev c (v : Fan r) : B := v.2.2.val

omit [AddCommGroup G] in
private theorem vertex_eq {v w : Fan r}
    (e : v.a = w.a) (f : v.b = w.b) (g : v.c = w.c) : v = w := by
  obtain ⟨a, ⟨⟨b,hb⟩, ⟨c,hc⟩⟩⟩ := v
  obtain ⟨a', ⟨⟨b',hb'⟩, ⟨c',hc'⟩⟩⟩ := w
  change a = a' at e
  change b = b' at f
  change c = c' at g
  subst a'; subst b'; subst c'; rfl

variable (sums : ∀ a b, r a b → (a : G) + b ∈ C)

def firstMap (v : Fan r) : C × C :=
  (⟨v.a + v.b, sums _ _ v.2.1.property⟩, ⟨v.a + v.c, sums _ _ v.2.2.property⟩)

def middleMap (v : Fan r) : B × B := (v.b, v.c)

def lastMap (v : Fan r) : C × B :=
  (⟨v.a + v.b, sums _ _ v.2.1.property⟩, v.c)

abbrev Paths := Chain (firstMap sums) (middleMap (r := r)) (lastMap sums)

private theorem path_equations (t : Paths sums) :
    ((t.start.a : G) + t.start.b = (t.left.a : G) + t.left.b) ∧
    ((t.start.a : G) + t.start.c = (t.left.a : G) + t.left.c) ∧
    t.left.b = t.right.b ∧ t.left.c = t.right.c ∧
    ((t.right.a : G) + t.right.b = (t.finish.a : G) + t.finish.b) ∧
    t.right.c = t.finish.c := by
  have e0 := t.2.1.2.property
  have e1 := t.2.1.1.property.trans t.2.2.1.property.symm
  have e2 := t.2.2.2.property.symm
  exact ⟨congrArg (fun p : C × C => (p.1 : G)) e0,
    congrArg (fun p : C × C => (p.2 : G)) e0, congrArg Prod.fst e1,
    congrArg Prod.snd e1, congrArg (fun p : C × B => (p.1 : G)) e2, congrArg Prod.snd e2⟩

private theorem recovered_difference (t : Paths sums) :
    (t.finish.a : G) - t.finish.c = (t.right.a : G) - t.finish.b +
      ((t.start.b : G) - t.start.c) := by
  obtain ⟨z0,z1,z2,z3,z4,z5⟩ := path_equations sums t
  have mid : (t.start.b : G) - t.start.c = (t.right.b : G) - t.right.c := by
    calc
      _ = ((t.start.a : G) + t.start.b) - ((t.start.a : G) + t.start.c) := by abel
      _ = ((t.left.a : G) + t.left.b) - ((t.left.a : G) + t.left.c) := by rw [z0,z1]
      _ = (t.right.b : G) - t.right.c := by rw [z2,z3]; abel
  rw [mid, ← z5]
  calc
    _ = ((t.finish.a : G) + t.finish.b) - t.finish.b - t.right.c := by abel
    _ = _ := by rw [← z4]; abel

def code (t : Paths sums) : Fan r × A × B := (t.start, t.right.a, t.finish.b)

theorem code_injective
    (sep : ∀ a b a' b', r a b → r a' b' → (a : G) - b = (a' : G) - b' → a = a' ∧ b = b') :
    Function.Injective (code sums) := by
  intro t u e
  have e0 : t.start = u.start := congrArg Prod.fst e
  have ea : t.right.a = u.right.a := congrArg (fun x => x.2.1) e
  have eb : t.finish.b = u.finish.b := congrArg (fun x => x.2.2) e
  have ed : (t.finish.a : G) - t.finish.c = (u.finish.a : G) - u.finish.c := by
    rw [recovered_difference sums t, recovered_difference sums u, e0, ea, eb]
  obtain ⟨e3a,e3c⟩ := sep _ _ _ _ t.finish.2.2.property u.finish.2.2.property ed
  have e3 := vertex_eq e3a eb e3c
  obtain ⟨t0,_,t2,t3,t4,t5⟩ := path_equations sums t
  obtain ⟨u0,_,u2,u3,u4,u5⟩ := path_equations sums u
  have eqb : t.right.b = u.right.b := by
    apply Subtype.ext
    apply add_left_cancel (a := (u.right.a : G))
    rw [← ea, t4, e3, ← u4, ea]
  have eqc := t5.trans ((congrArg c e3).trans u5.symm)
  have e2 := vertex_eq ea eqb eqc
  have e1b := t2.trans (eqb.trans u2.symm)
  have e1c := t3.trans (eqc.trans u3.symm)
  have e1a : t.left.a = u.left.a := by
    apply Subtype.ext
    apply add_right_cancel (b := (u.left.b : G))
    rw [← e1b, ← t0, e0, u0, e1b]
  exact Chain.vertices_determine e0 (vertex_eq e1a e1b e1c) e2 e3

#print axioms Green33Projection.Chain.vertices_determine
#print axioms Green33Projection.Fan.code_injective

end Fan
end
end Green33Projection
