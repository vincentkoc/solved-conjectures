import Green51SubsquareOmissionRoots

/-! # Small safe roots covering each allowed part of an affine line -/

open scoped Pointwise

open Finset Green33BinaryDirections
open scoped Classical Pointwise

namespace Green51MaskLift

variable {V K : Type*} [AddCommGroup V] [DecidableEq V] [Fintype V]
    [AddCommGroup K] [DecidableEq K] [Fintype K]

def switch (two : ∀ v : V,v+v=0) (c : V) : ZMod 2 →+ V where
  toFun i := if i=0 then 0 else c
  map_zero' := by simp
  map_add' x y := by
    have values : ∀ z : ZMod 2,z=0 ∨ z=1 := by decide
    rcases values x with rfl|rfl <;> rcases values y with rfl|rfl <;>
      simp [two,show (1 : ZMod 2)+1=0 by decide]

def lineMap (two : ∀ v : V,v+v=0) (F : K →+ V) (c : V) : K × ZMod 2 →+ V :=
  F.coprod (switch two c)

theorem line_piece (two : ∀ v : V,v+v=0) (ktwo : ∀ v : K,v+v=0)
    (F : K →+ V) (inj : Function.Injective F) (c : V) (D : Finset V) (zero : 0 ∉ D)
    (m k : ℕ) (sz : Fintype.card K=2^m) (kp : 0 < k)
    (small : (2*D.card)^k ≤ (2^((m+2)/2))^(k-1))
    (scale : (24*k)^(3*k) < 2^((m+2)/2)) :
    ∃ P : Finset V,P.card ≤ 6*k*2^((m+2)/2) ∧ Disjoint (P+P) D ∧
      ∀ x : K,F x+c ∉ D → F x+c ∈ P+P := by
  classical
  let f := lineMap two F c
  let T := univ.filter fun x => f x ∈ D
  have mem (x : K × ZMod 2) : x ∈ T ↔ f x ∈ D := by simp [T]
  have card : T.card ≤ (D ×ˢ (univ : Finset (ZMod 2))).card := by
    apply card_le_card_of_injOn (fun x : K × ZMod 2 => (f x,x.2))
    · intro x hx
      exact mem_product.mpr ⟨(mem x).mp hx,mem_univ _⟩
    · intro x hx y hy eq
      have last := congrArg Prod.snd eq
      have first := congrArg Prod.fst eq
      change x.2=y.2 at last
      change F x.1+switch two c x.2=F y.1+switch two c y.2 at first
      rw [last] at first
      exact Prod.ext (inj (add_right_cancel first)) last
  have mass : T.card ≤ 2*D.card := by simpa [Nat.mul_comm] using card
  have order : Fintype.card (K × ZMod 2)=Fintype.card (Cube (m+1)) := by
    rw [Fintype.card_prod,ZMod.card,cube_card,sz,pow_succ]
  have prodTwo (x : K × ZMod 2) : x+x=0 :=
    Prod.ext (ktwo _) (ZModModule.add_self _)
  obtain ⟨e⟩ := elementary_equiv prodTwo cube_two order
  let S := T.map e.toEmbedding
  have rel (z : Cube (m+1)) : z ∈ S ↔ e.symm z ∈ T := by
    change z ∈ T.map e.toEquiv.toEmbedding ↔ _
    rw [mem_map_equiv];rfl
  have nz : 0 ∉ S := fun h => zero (by simpa using (mem _).mp ((rel _).mp h))
  have cap : S.card^k ≤ (2^((m+1+1)/2))^(k-1) := by
    rw [show S.card=T.card by simp [S]]
    exact (Nat.pow_le_pow_left mass k).trans small
  obtain ⟨W,eq,cost⟩ := Green51RepeatedAxes.cube_power (m+1) k (by omega) kp S nz cap scale
  let g := f.comp e.symm.toAddMonoidHom
  refine ⟨W.image g,card_image_le.trans cost,?_,?_⟩
  · rw [←image_add,eq]
    apply disjoint_left.mpr
    intro z hz bad
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact mem_compl.mp ha ((rel _).mpr ((mem _).mpr bad))
  · intro x hx
    rw [←image_add,eq]
    let z : K × ZMod 2 := (x,1)
    have val : f z=F x+c := by change F x+(if (1 : ZMod 2)=0 then 0 else c)=_;simp
    refine mem_image.mpr ⟨e z,mem_compl.mpr ?_,?_⟩
    · intro h
      have hz := (rel _).mp h
      rw [e.symm_apply_apply] at hz
      exact hx (val ▸ (mem _).mp hz)
    · exact (congrArg f (e.symm_apply_apply z)).trans val

end Green51MaskLift

#print axioms Green51MaskLift.line_piece
