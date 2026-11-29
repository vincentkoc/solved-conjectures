import Green33QuarticSeed

/-! An exact comparison construction over a two-dimensional prime-field
kernel. Each quotient label carries one whole line of its assigned slope. -/
namespace Green33ForcedLift
open Finset Green33StrictReduction Green33QuarticSeed
open scoped Pointwise
variable {H : Type*} [AddCommGroup H] [DecidableEq H] {p : ℕ} [Fact p.Prime]

private def linePoint (S : Finset H) (slope : S → ZMod p) (v : S × ZMod p) : H × ZMod p × ZMod p :=
  (v.1.val,v.2,slope v.1*v.2)

def planeLift (S : Finset H) (slope : S → ZMod p) : Finset (H × ZMod p × ZMod p) :=
  univ.image (linePoint S slope)

omit [AddCommGroup H] in
theorem plane_card (S : Finset H) (slope : S → ZMod p) : (planeLift S slope).card=S.card*p := by
  have inj : Function.Injective (linePoint S slope) := by
    intro x y h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (congrArg (fun z => z.2.1) h)
  simp [planeLift,card_image_of_injective _ inj,Fintype.card_prod,ZMod.card]

omit [AddCommGroup H] in
theorem plane_support (S : Finset H) (slope : S → ZMod p) :
    ∀ x∈planeLift S slope, x.1∈S := by
  intro x hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hx
  exact v.1.property

theorem plane_strict (S : Finset H) (seedCover : StrictCover S) (slope : S → ZMod p)
    (distinct : Function.Injective slope) : StrictCover (planeLift S slope) := by
  rintro ⟨z,v,w⟩
  obtain ⟨a,ha,b,hb,ab,sum⟩ := seedCover z
  let i : S := ⟨a,ha⟩
  let j : S := ⟨b,hb⟩
  have neq : slope i≠slope j := fun h => ab (congrArg Subtype.val (distinct h))
  let t := (w-slope j*v)/(slope i-slope j)
  have solve : (slope i-slope j)*t=w-slope j*v := by
    dsimp only [t]
    field_simp [sub_ne_zero.mpr neq]
  refine ⟨linePoint S slope (i,t),mem_image_of_mem _ (mem_univ _),
    linePoint S slope (j,v-t),mem_image_of_mem _ (mem_univ _),fun eq => ab (congrArg Prod.fst eq),?_⟩
  apply Prod.ext sum
  apply Prod.ext
  · change t+(v-t)=v
    ring
  · change slope i*t+slope j*(v-t)=w
    linear_combination solve

theorem quartic_plane_sharp (p : ℕ) [Fact p.Prime] (large : 130≤p) :
    ∃ A : Finset (ZMod 130 × ZMod p × ZMod p), StrictCover A ∧
      (∀ a∈A, a.1∈seed) ∧ A.card=18*p := by
  let slope (a : seed) : ZMod p := a.val.val
  have inj : Function.Injective slope := by
    intro a b eq
    apply Subtype.ext
    apply ZMod.val_injective
    have val := congrArg ZMod.val eq
    simpa only [slope,ZMod.val_natCast_of_lt (a.val.val_lt.trans_le large),
      ZMod.val_natCast_of_lt (b.val.val_lt.trans_le large)] using val
  refine ⟨planeLift seed slope,plane_strict seed seed_strict slope inj,plane_support seed slope,?_⟩
  rw [plane_card]
  have k : seed.card=18 := by decide +kernel
  rw [k]

#print axioms plane_card
#print axioms plane_support
#print axioms plane_strict
#print axioms quartic_plane_sharp
end Green33ForcedLift
