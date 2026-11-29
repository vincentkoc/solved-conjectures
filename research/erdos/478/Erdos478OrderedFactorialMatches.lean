import Erdos478RationalMatchOrientations

/-! # Ordered representatives for a common image of two scaled factorial windows -/
namespace Erdos478.RisingOverlaps
open Finset AnchorQuotients
open scoped Classical
variable {p ℓ v : ℕ}

def valAt (a : Anchor ℓ v p) (c : ZMod p) (i : ℕ) : ZMod p := c*(a.s+i).factorial

noncomputable def window (a : Anchor ℓ v p) (c : ZMod p) (L h : ℕ) : Finset (ZMod p) :=
  (Icc L h).image (valAt a c)

theorem window_zero (a : Anchor ℓ v p) (c : ZMod p) (h : ℕ) : window a c 0 h=a.scaled h c := by
  ext y
  simp [window,Anchor.mem_scaled,valAt]

structure Matches (a b : Anchor ℓ v p) (c e : ZMod p) (L h M k n : ℕ) where
  left : Fin n → ℕ
  right : Fin n → ℕ
  increasing : StrictMono left
  separate : Function.Injective right
  left_bounds : ∀ t,L≤left t ∧ left t≤h
  right_bounds : ∀ t,M≤right t ∧ right t≤k
  match_val : ∀ t,valAt a c (left t)=valAt b e (right t)

theorem extract_matches (a b : Anchor ℓ v p) (c e : ZMod p) (L h M k : ℕ) {n : ℕ}
    (enough : n≤(window a c L h ∩ window b e M k).card) : Nonempty (Matches a b c e L h M k n) := by
  classical
  let S := window a c L h ∩ window b e M k
  have choices (x : S) : ∃ i j,(L ≤ i ∧ i≤h) ∧ (M≤j ∧ j≤k) ∧ valAt a c i=x.val ∧ valAt b e j=x.val := by
    have both := mem_inter.mp x.prop
    obtain ⟨i,hi,ei⟩ := mem_image.mp both.1
    obtain ⟨j,hj,ej⟩ := mem_image.mp both.2
    exact ⟨i,j,mem_Icc.mp hi,mem_Icc.mp hj,ei,ej⟩
  choose f g bounds using choices
  have fi : Function.Injective f := fun x y eq => Subtype.ext
    ((bounds x).2.2.1.symm.trans ((congrArg (valAt a c) eq).trans (bounds y).2.2.1))
  have gi : Function.Injective g := fun x y eq => Subtype.ext
    ((bounds x).2.2.2.symm.trans ((congrArg (valAt b e) eq).trans (bounds y).2.2.2))
  let indices := univ.image f
  have size : n ≤ indices.card := by simpa only [indices,card_image_of_injective _ fi,card_univ,Fintype.card_coe] using enough
  let take (i : Fin n) := indices.orderEmbOfFin rfl (i.castLE size)
  have mono : StrictMono take := fun i j h => (indices.orderEmbOfFin rfl).strictMono (by exact h : i.castLE size < j.castLE size)
  have rep (i : Fin n) : ∃ x : S,f x=take i := by
    have hi := indices.orderEmbOfFin_mem rfl (i.castLE size)
    obtain ⟨x,_,eq⟩ := mem_image.mp hi
    exact ⟨x,eq⟩
  choose r hr using rep
  refine ⟨⟨take,fun i => g (r i),mono,?_,?_,fun i => (bounds (r i)).2.1,?_⟩⟩
  · intro i j eq
    exact mono.injective ((hr i).symm.trans ((congrArg f (gi eq)).trans (hr j)))
  · exact fun i => hr i ▸ (bounds (r i)).1
  · intro i
    rw [←hr i,(bounds (r i)).2.2.1,(bounds (r i)).2.2.2]

namespace Matches
open RationalWindow
variable {a b : Anchor ℓ v p} {c e : ZMod p} {L h M k n : ℕ}
variable (T : Matches a b c e L h M k n)

theorem agree [Fact p.Prime] {Q H : ℕ} (good : ¬Hit 1 0 p Q H) (qa : a.q≤Q) (qb : b.q≤Q)
    (hH : h≤H) (kH : k≤H) (va : a.s+h<p) (vb : b.s+k<p) (hc : c≠0) (i j : Fin n) :
    Agree a b (T.left i) (T.left j) (T.right i) (T.right j) := by
  have li := (T.left_bounds i).2
  have lj := (T.left_bounds j).2
  have ri := (T.right_bounds i).2
  have rj := (T.right_bounds j).2
  have ai := Anchor.factorial_ne_zero (p:=p) (by omega : a.s+T.left i<p)
  have bi := Anchor.factorial_ne_zero (p:=p) (by omega : b.s+T.right i<p)
  have values : (a.ordered (T.left i) (T.left j)).value p=(b.ordered (T.right i) (T.right j)).value p := by
    rw [Anchor.ordered_value _ (by omega) (by omega),Anchor.ordered_value _ (by omega) (by omega)]
    apply (div_eq_div_iff ai bi).mpr
    apply mul_left_cancel₀ hc
    calc
      _ = valAt a c (T.left j)*((b.s+T.right i).factorial:ZMod p) := by unfold valAt;ring
      _ = valAt b e (T.right j)*((b.s+T.right i).factorial:ZMod p) := by rw [T.match_val]
      _ = valAt b e (T.right i)*((b.s+T.right j).factorial:ZMod p) := by unfold valAt;ring
      _ = _ := by rw [←T.match_val];unfold valAt;ring
  have rat := (Label.equality_at_good good (a.ordered_fits qa (li.trans hH) (lj.trans hH))
    (b.ordered_fits qb (ri.trans kH) (rj.trans kH))
    (Anchor.ordered_den_nonzero a (by omega)) (Anchor.ordered_den_nonzero b (by omega))).mp values
  simpa only [Agree,ordered_rational] using rat

theorem exclude_alignment [Fact p.Prime] (apart : a≠b ∨ c≠e) (va : a.s+h<p) (i : Fin n)
    (same : a=b ∧ T.left i=T.right i) : False := by
  have good := Anchor.factorial_ne_zero (p:=p) (show a.s+T.left i<p by have := (T.left_bounds i).2;omega)
  have eq := T.match_val i
  unfold valAt at eq
  rw [←congrArg Anchor.s same.1,←same.2] at eq
  exact apart.elim (fun ne => ne same.1) (fun ne => ne (mul_right_cancel₀ good eq))

#print axioms agree
#print axioms exclude_alignment
end Matches
#print axioms extract_matches
end Erdos478.RisingOverlaps
