import Green33ConsistentLiftRows
import Green33FixedKernelTrimming
open Finset Green33ApproximateCovers Green33StrictReduction Green33KernelLaw
open scoped Pointwise
namespace Green33TwoSheetTrades
variable {m : ℕ+}

/-- The number of incomplete quotient rows and the number of missing
strict physical sums differ by at most a factor of two. -/
theorem hole_bounds (A : Finset (Upstairs m)) :
    (completeRows A)ᶜ.card ≤ (strictSums A)ᶜ.card ∧
      (strictSums A)ᶜ.card ≤ 2*(completeRows A)ᶜ.card := by
  classical
  let E := (strictSums A)ᶜ
  let D := E.image (proj m)
  have eq : (completeRows A)ᶜ=D := compl_compl _
  rw [eq]
  refine ⟨card_image_le,?_⟩
  have sub : E ⊆ (D ×ˢ (univ : Finset (ZMod 2))).image (fun p => pack p.1 p.2) := by
    intro x hx
    obtain ⟨t,ht⟩ := pack_surjective x
    exact mem_image.mpr ⟨⟨proj m x,t⟩,mem_product.mpr ⟨mem_image_of_mem _ hx,mem_univ _⟩,ht⟩
  simpa only [card_product,card_univ,ZMod.card,Nat.mul_comm] using (card_le_card sub).trans card_image_le

/-- An injectively projected set is one lift of its projected labels. -/
theorem lift_of_injective (A : Finset (Upstairs m)) (one : Set.InjOn (proj m) A) :
    ∃ f : ZMod m → ZMod 2, (A.image (proj m)).image (liftOne f)=A := by
  classical
  let choice (c : ZMod m) (hc : c∈A.image (proj m)) := (mem_image.mp hc).choose
  have spec (c : ZMod m) (hc : c∈A.image (proj m)) :
      choice c hc∈A ∧ proj m (choice c hc)=c := (mem_image.mp hc).choose_spec
  let f (c : ZMod m) : ZMod 2 := if h : c∈A.image (proj m) then (pack_surjective (choice c h)).choose else 0
  have entry (c : ZMod m) (hc : c∈A.image (proj m)) : liftOne f c=choice c hc := by
    have h := (pack_surjective (choice c hc)).choose_spec
    simp only [liftOne,f,dif_pos hc]
    exact (congrArg (fun j => pack j (pack_surjective (choice c hc)).choose) (spec c hc).2.symm).trans h
  refine ⟨f,?_⟩
  ext y
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := mem_image.mp h
    rw [entry c hc]
    exact (spec c hc).1
  · intro hy
    have hc := mem_image_of_mem (proj m) hy
    exact mem_image.mpr ⟨_,hc,(entry _ hc).trans (one (spec _ hc).1 hy (spec _ hc).2)⟩

/-- Deleting r points of a strict basis creates at most r|T| holes. -/
theorem strict_trim_holes {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G] (T A : Finset G)
    (strict : ∀ x, ∃ a∈T, ∃ b∈T, a≠b ∧ a+b=x) :
    (strictSums A)ᶜ.card ≤ (T \ A).card*T.card := by
  apply le_trans (card_le_card (show (strictSums A)ᶜ ⊆ (T \ A)+T from ?_)) card_add_le
  intro y miss
  obtain ⟨a,ha,b,hb,ne,rfl⟩ := strict y
  by_cases x : a∈A
  · have z : b∉A := fun h => (mem_compl.mp miss) (mem_strictSums.mpr ⟨a,x,b,h,ne,rfl⟩)
    exact mem_add.mpr ⟨b,mem_sdiff.mpr ⟨hb,z⟩,a,ha,add_comm ..⟩
  · exact add_mem_add (mem_sdiff.mpr ⟨ha,x⟩) hb
#print axioms hole_bounds
#print axioms lift_of_injective
#print axioms strict_trim_holes
end Green33TwoSheetTrades
