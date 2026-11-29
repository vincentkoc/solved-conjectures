import Green51GraphSplitExtensions
import Green51PartialGraphSquares

/-! # Exact cardinality and squares of finite partial graph lifts -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green51OneHoleRoots Green51BoundaryPairs Green51FibreGraphs Green51NestedRootSizes
open Green51SparseRootExamples
open scoped Classical Pointwise
variable {W V : Type*} [AddCommGroup W] [Fintype W] [DecidableEq W]
variable [AddCommGroup V] [Fintype V] [DecidableEq V]

def tube (S : Finset W) (f : W→V) (B : Finset V) := originRow W B + partialGraph S f

theorem tube_mem (S : Finset W) (f : W→V) (B : Finset V) (w : W) (a : V) :
    (w,a)∈tube S f B ↔ w∈S ∧ ∃ b∈B, b+f w=a := by
  constructor
  · intro h
    obtain ⟨⟨v,b⟩,hv,⟨x,y⟩,hx,eq⟩ := mem_add.mp h
    obtain ⟨hb,rfl⟩ : b∈B ∧ 0=v := by simpa [originRow] using hv
    obtain ⟨xs,rfl⟩ := (mem_partialGraph ..).mp hx
    have wx : x=w := by simpa using congrArg Prod.fst eq
    subst x
    exact ⟨xs,b,hb,congrArg Prod.snd eq⟩
  · rintro ⟨ws,b,hb,rfl⟩
    exact mem_add.mpr ⟨(0,b),by simpa [originRow] using hb,(w,f w),
      (mem_partialGraph ..).mpr ⟨ws,rfl⟩,Prod.ext (zero_add _) rfl⟩

theorem tube_card (S : Finset W) (f : W→V) (B : Finset V) : (tube S f B).card=B.card*S.card := by
  let g : W×V→W×V := fun z => (z.1,z.2+f z.1)
  have inj : Function.Injective g := by
    rintro ⟨x,b⟩ ⟨y,c⟩ eq
    obtain rfl : x=y := congrArg Prod.fst eq
    exact Prod.ext rfl (add_right_cancel (congrArg Prod.snd eq))
  have eq : tube S f B=(S×ˢB).image g := by
    ext ⟨w,a⟩
    rw [tube_mem]
    constructor
    · rintro ⟨ws,b,hb,rfl⟩
      exact mem_image.mpr ⟨(w,b),mem_product.mpr ⟨ws,hb⟩,rfl⟩
    · rintro h
      obtain ⟨⟨x,b⟩,mem,eq⟩ := mem_image.mp h
      obtain rfl : x=w := congrArg Prod.fst eq
      exact ⟨(mem_product.mp mem).1,b,(mem_product.mp mem).2,congrArg Prod.snd eq⟩
  rw [eq,card_image_of_injective _ inj,card_product,mul_comm]

theorem tube_zero {S : Finset W} {f : W→V} {B : Finset V} (zs : 0∈S) (zf : f 0=0) (zb : 0∈B) :
    (0 : W×V)∈tube S f B :=
  (tube_mem ..).mpr ⟨zs,0,zb,by simp [zf]⟩

variable [Module (ZMod 2) W] [Module (ZMod 2) V]

theorem tube_square {S : Finset W} {f : W→V} {B : Finset V} (ne : S.Nonempty)
    (good : CompleteOn S f) (zb : 0∈B) (w : W) (a : V) :
    (w,a)∈tube S f B+tube S f B ↔ w≠0 ∨ a∈B+B := by
  unfold tube
  rw [add_add_add_comm]
  constructor
  · intro h
    obtain ⟨⟨v,b⟩,hv,⟨x,y⟩,hx,eq⟩ := mem_add.mp h
    obtain ⟨rfl,hb⟩ := (origin_square ..).mp hv
    have wx : x=w := by simpa using congrArg Prod.fst eq
    subst x
    rcases (partial_square S f ne good w y).mp hx with h|rfl
    · exact Or.inl h
    · exact Or.inr (by convert hb using 1; simpa using (congrArg Prod.snd eq).symm)
  · rintro (hw|hb)
    · exact mem_add.mpr ⟨(0,0),(origin_square ..).mpr ⟨rfl,by simpa using add_mem_add zb zb⟩,
        (w,a),(partial_square S f ne good w a).mpr (Or.inl hw),zero_add _⟩
    · exact mem_add.mpr ⟨(0,a),(origin_square ..).mpr ⟨rfl,hb⟩,
        (w,0),(partial_square S f ne good w 0).mpr (Or.inr rfl),Prod.ext (zero_add _) (add_zero _)⟩

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.tube
#print axioms Green51MultiplicativeRootSizes.tube_mem
#print axioms Green51MultiplicativeRootSizes.tube_card
#print axioms Green51MultiplicativeRootSizes.tube_zero
#print axioms Green51MultiplicativeRootSizes.tube_square
