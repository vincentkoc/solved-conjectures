import Erdos722FramedSubspaceTriples

/-! # Counting dimension strata of ordered pairwise-disjoint triples of subspaces -/
namespace Erdos722.SlopeCensus
open Module
noncomputable section

abbrev TripleStratum (V : Type*) [AddCommGroup V] [Module F V] (a b c h : ℕ) :=
  {t : Grass V a × Grass V b × Grass V c // tripleShape (a+b+c) h t.1.1 t.2.1.1 t.2.2.1}

def stratumCount (n a b c h : ℕ) := relationCount a b c h*frameCount n (a+b+c-h)/
  (basisCount a*(basisCount b*basisCount c))

private def restrictedFibre {A B : Type*} (f : A → B) (q : B → Prop) (b : {x // q x}) :
    {x : {a // q (f a)} // (⟨f x.1,x.2⟩ : {y // q y})=b} ≃ {z // f z=b.1} where
  toFun x := ⟨x.1.1,congrArg Subtype.val x.2⟩
  invFun z := ⟨⟨z.1,z.2.symm ▸ b.2⟩,Subtype.ext z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def threeFibres {A B C X Y Z : Type*} (f : A → X) (g : B → Y) (j : C → Z) (t : X×Y×Z) :
    {v : A×B×C // (f v.1,g v.2.1,j v.2.2)=t} ≃
    {a // f a=t.1} × {b // g b=t.2.1} × {c // j c=t.2.2} where
  toFun v := (⟨v.1.1,congrArg Prod.fst v.2⟩,⟨v.1.2.1,congrArg (fun p => p.2.1) v.2⟩,
    ⟨v.1.2.2,congrArg (fun p => p.2.2) v.2⟩)
  invFun v := ⟨(v.1.1,v.2.1.1,v.2.2.1),Prod.ext v.1.2 (Prod.ext v.2.1.2 v.2.2.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {A B C V : Type*} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]
  [AddCommGroup C] [Module F C] [AddCommGroup V] [Module F V] [Finite A] [Finite B] [Finite C] [Finite V]

theorem forget_bases_count (h : ℕ) :
    Nat.card (FramedTriples A B C V h) =
      Nat.card (TripleStratum V (finrank F A) (finrank F B) (finrank F C) h)*
        (basisCount (finrank F A)*(basisCount (finrank F B)*basisCount (finrank F C))) := by
  let ranges := fun t : Frame A V × Frame B V × Frame C V =>
    (frameRange t.1,frameRange t.2.1,frameRange t.2.2)
  let q := fun t : Grass V (finrank F A) × Grass V (finrank F B) × Grass V (finrank F C) =>
    tripleShape (finrank F A+finrank F B+finrank F C) h t.1.1 t.2.1.1 t.2.2.1
  let forget := fun z : FramedTriples A B C V h => (⟨ranges z.1,z.2⟩ : {t // q t})
  apply uniform_fibres forget
  intro W
  let e := (restrictedFibre ranges q W).trans (threeFibres frameRange frameRange frameRange W.1)
  refine (Nat.card_congr e).trans ?_
  rw [Nat.card_prod,Nat.card_prod,Nat.card_congr (rangeFibre W.1.1),
    Nat.card_congr (rangeFibre W.1.2.1),Nat.card_congr (rangeFibre W.1.2.2),
    frame_card_all,frame_card_all,frame_card_all,W.1.1.2,W.1.2.1.2,W.1.2.2.2]
  rfl

theorem triple_card (a b c h : ℕ) :
    Nat.card (TripleStratum V a b c h)=stratumCount (finrank F V) a b c h := by
  have count := forget_bases_count (A:=Plane a) (B:=Plane b) (C:=Plane c) (V:=V) h
  rw [Nat.card_congr (framedRelations h),relationMaps_card] at count
  rw [show finrank F (Plane a)=a from finrank_fin_fun F,
    show finrank F (Plane b)=b from finrank_fin_fun F,
    show finrank F (Plane c)=c from finrank_fin_fun F] at count
  rw [stratumCount,count,Nat.mul_div_cancel _ (Nat.mul_pos (basisCount_pos a) (Nat.mul_pos (basisCount_pos b) (basisCount_pos c)))]

#print axioms forget_bases_count
#print axioms triple_card
end
end Erdos722.SlopeCensus
