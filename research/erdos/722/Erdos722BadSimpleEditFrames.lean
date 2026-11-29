import Erdos722EvenMonochromaticSupports
import Erdos722SimplePlaneFibreCount

/-! # Counting the ordered simple frames that cannot be enforced by a single edit -/
namespace Erdos722.EditRadius
open Finset FourPoint IndexTwoMotions IndexFourMotions PlaneSpectrum
open scoped Classical
noncomputable section

def badPairs (d : ℕ) := (simplePairs d).filter fun p => ¬GoodFrame p.1 p.2

theorem bad_pair_count (d : ℕ) :
    (badPairs d).card=6*(2^d-1)*(2^d-2) := by
  let E := evenSupports d
  let D := colours.offDiag ×ˢ E.offDiag
  let f (p : (Fibre×Fibre)×(Finset (Option (Fin d))×Finset (Option (Fin d)))) :=
    (monoMask p.1.1 p.2.1,monoMask p.1.2 p.2.2)
  have inC (c : Fibre) : c∈colours ↔ c≠0 := by simp [colours]
  have inE (S : Finset (Option (Fin d))) : S∈E ↔ S.Nonempty ∧ Even S.card := by
    simp [E,evenSupports,nonempty_iff_ne_empty]
  have desc (c b : Fibre) (S T : Finset (Option (Fin d))) : ((c,b),(S,T))∈D ↔
      (c≠0 ∧ b≠0 ∧ c≠b) ∧ ((S.Nonempty ∧ Even S.card) ∧ (T.Nonempty ∧ Even T.card) ∧ S≠T) := by
    simp only [D,mem_product,mem_offDiag,inC,inE]
  have parametrized : badPairs d=D.image f := by
    ext ⟨m,n⟩
    constructor
    · intro h
      obtain ⟨pair,bad⟩ := mem_filter.mp h
      obtain ⟨mn,sm,sn⟩ := mem_filter.mp pair
      obtain ⟨m0,n0,_⟩ := (masks_spec _).mp mn
      obtain ⟨c,hc,S,hs,rfl⟩ := simple_mono m0 sm
      obtain ⟨b,hb,T,ht,rfl⟩ := simple_mono n0 sn
      change ¬GoodFrame (monoMask c S) (monoMask b T) at bad
      simp only [GoodFrame,simple_sum_mono hc hb hs ht,even_mono hc,even_mono hb,not_or,not_not] at bad
      exact mem_image.mpr ⟨((c,b),(S,T)),(desc ..).mpr ⟨⟨hc,hb,bad.1.1⟩,⟨hs,bad.2.1⟩,⟨ht,bad.2.2⟩,bad.1.2⟩,rfl⟩
    · intro h
      obtain ⟨⟨⟨c,b⟩,S,T⟩,mem,eq⟩ := mem_image.mp h
      obtain ⟨⟨hc,hb,cb⟩,⟨hs,es⟩,⟨ht,et⟩,st⟩ := (desc ..).mp mem
      change (monoMask c S,monoMask b T)=(m,n) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      have diff : monoMask c S≠monoMask b T := fun e => cb (mono_unique hc hb hs e).1
      have pair := (masks_spec (monoMask c S,monoMask b T)).mpr ⟨mono_nonzero hc hs,mono_nonzero hb ht,diff⟩
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨pair,mono_simple ..,mono_simple ..⟩,?_⟩
      change ¬GoodFrame (monoMask c S) (monoMask b T)
      simp [GoodFrame,simple_sum_mono hc hb hs ht,even_mono hc,even_mono hb,cb,st,es,et]
  have inj : Set.InjOn f D := by
    rintro ⟨⟨c,b⟩,S,T⟩ u ⟨⟨e,v⟩,U,V⟩ w eq
    obtain ⟨⟨hc,hb,_⟩,⟨hs,_⟩,⟨ht,_⟩,_⟩ := (desc ..).mp u
    obtain ⟨⟨he,hv,_⟩,_⟩ := (desc ..).mp w
    obtain ⟨rfl,rfl⟩ := mono_unique hc he hs (congrArg Prod.fst eq)
    obtain ⟨rfl,rfl⟩ := mono_unique hb hv ht (congrArg Prod.snd eq)
    rfl
  have six : colours.offDiag.card=6 := by decide +kernel
  rw [parametrized,card_image_of_injOn inj,card_product,six,offDiag_card,←Nat.mul_sub_one,show E.card=2^d-1 from even_support_count d]
  rw [Nat.sub_sub,Nat.mul_assoc]

#print axioms bad_pair_count
end
end Erdos722.EditRadius
