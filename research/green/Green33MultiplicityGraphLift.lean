import Green33PowerSlopes

/-! # Ordered representations above complementary graphs

Distinct seed labels carry transverse graphs.  Projection from the larger
representation fibre hits every ordered seed representation with distinct labels.
The remaining labels can be repaired with a common set and a translated set. -/

namespace Green33MultiplicityGraphLift

open Finset

variable {H V : Type*} [AddCommGroup H] [AddCommGroup V]

/-- `false` counts sums and `true` counts differences. -/
def sign (d : Bool) (x : H) : H := if d then -x else x

@[simp] lemma sign_twice (d : Bool) (x : H) : sign d (sign d x) = x := by
  cases d <;> simp [sign]

@[simp] lemma sign_prod (d : Bool) (x : H × V) :
    sign d x = (sign d x.1, sign d x.2) := by cases d <;> rfl

@[simp] lemma map_sign (d : Bool) (f : H →+ V) (x : H) :
    f (sign d x) = sign d (f x) := by cases d <;> simp [sign]

/-- Ordered pairs of elements with prescribed signed sum. -/
def pairs [DecidableEq H] (d : Bool) (A B : Finset H) (h : H) : Finset (H × H) :=
  (A ×ˢ B).filter fun z => z.1 + sign d z.2 = h

@[simp] lemma mem_pairs [DecidableEq H] {d : Bool} {A B : Finset H} {h a b : H} :
    (a,b) ∈ pairs d A B h ↔ a ∈ A ∧ b ∈ B ∧ a + sign d b = h := by
  simp [pairs, and_assoc]

/-- Every two distinct graphs with surjective slope difference cover the plane,
in either sign convention. -/
lemma transverse (d : Bool) (f g : V →+ V) (hs : Function.Surjective (f-g))
    (x y : V) : ∃ u v, u + sign d v = x ∧ f u + sign d (g v) = y := by
  obtain ⟨u,hu⟩ := hs (y-g x)
  refine ⟨u,sign d (x-u),by simp,?_⟩
  rw [map_sign, sign_twice, map_sub]
  change f u - g u = y - g x at hu
  calc
    f u + (g x - g u) = (f u-g u) + g x := by abel
    _ = y := by rw [hu]; abel

variable [DecidableEq H] [DecidableEq V] [Fintype V]

/-- Attach the graph of the corresponding slope at every seed label. -/
def graphs (S : Finset H) (f : H → V →+ V) : Finset (H × V × V) :=
  (S ×ˢ (univ : Finset V)).image fun z => (z.1,z.2,f z.1 z.2)

omit [AddCommGroup H] in
lemma mem_graphs (S : Finset H) (f : H → V →+ V) {a : H} (ha : a ∈ S) (u : V) :
    (a,u,f a u) ∈ graphs S f :=
  mem_image.mpr ⟨(a,u),mem_product.mpr ⟨ha,mem_univ _⟩,rfl⟩

omit [AddCommGroup H] in
lemma card_graphs (S : Finset H) (f : H → V →+ V) :
    (graphs S f).card = S.card * Fintype.card V := by
  have hi : Function.Injective (fun z : H × V => (z.1,z.2,f z.1 z.2)) := by
    intro x y h
    exact Prod.ext (congrArg (fun z : H × V × V => z.1) h) (congrArg (fun z : H × V × V => z.2.1) h)
  rw [graphs,card_image_of_injective _ hi,card_product,card_univ]

/-- The fibre after lifting has at least as many representations as the seed
fibre once diagonal pairs have been excluded. -/
theorem offdiagonal_le {S : Finset H} {f : H → V →+ V} (d : Bool)
    (hs : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → Function.Surjective (f a - f b))
    {B : Finset (H × V × V)} (hB : graphs S f ⊆ B) (h : H) (x y : V) :
    ((pairs d S S h).filter fun p => p.1 ≠ p.2).card ≤ (pairs d B B (h,x,y)).card := by
  refine card_le_card_of_surjOn (fun z => (z.1.1,z.2.1)) ?_
  rintro ⟨a,b⟩ hab
  obtain ⟨⟨ha,hb,hh⟩,hne⟩ := (show (a ∈ S ∧ b ∈ S ∧ a+sign d b=h) ∧ a ≠ b by
    simpa only [mem_coe, mem_filter, mem_pairs] using hab)
  obtain ⟨u,v,hx,hy⟩ := transverse d (f a) (f b) (hs a ha b hb hne) x y
  refine ⟨((a,u,f a u),(b,v,f b v)),mem_pairs.mpr
    ⟨hB (mem_graphs _ _ ha u),hB (mem_graphs _ _ hb v),?_⟩,rfl⟩
  simp only [sign_prod]
  exact Prod.ext hh (Prod.ext hx hy)

/-- The second set of each patch may serve every copy of the first set at its
own target label. The representation count remains ordered even at label zero. -/
theorem patch_le {W : Type*} [AddCommGroup W] [DecidableEq W] (d : Bool)
    {P Q : Finset W} {B : Finset (H × W)} {h : H}
    (hp : ∀ u ∈ P, (0,u) ∈ B) (hq : ∀ v ∈ Q, (sign d h,v) ∈ B) (w : W) :
    (pairs d P Q w).card ≤ (pairs d B B (h,w)).card := by
  refine card_le_card_of_injOn (fun z => ((0,z.1),(sign d h,z.2))) ?_ ?_
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,hh⟩ := mem_pairs.mp huv
    refine mem_pairs.mpr ⟨hp u hu,hq v hv,?_⟩
    simp only [sign_prod, sign_twice]
    exact Prod.ext (zero_add _) hh
  · intro a _ b _ h'
    exact Prod.ext (congrArg (fun z => z.1.2) h') (congrArg (fun z => z.2.2) h')

#print axioms Green33MultiplicityGraphLift.sign
#print axioms Green33MultiplicityGraphLift.sign_twice
#print axioms Green33MultiplicityGraphLift.sign_prod
#print axioms Green33MultiplicityGraphLift.map_sign
#print axioms Green33MultiplicityGraphLift.pairs
#print axioms Green33MultiplicityGraphLift.mem_pairs
#print axioms Green33MultiplicityGraphLift.transverse
#print axioms Green33MultiplicityGraphLift.graphs
#print axioms Green33MultiplicityGraphLift.mem_graphs
#print axioms Green33MultiplicityGraphLift.card_graphs
#print axioms Green33MultiplicityGraphLift.offdiagonal_le
#print axioms Green33MultiplicityGraphLift.patch_le

end Green33MultiplicityGraphLift
