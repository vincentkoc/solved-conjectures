import Green51ShortenedRelations

/-! # Count even zero sums by the affine relation code -/


open Finset Green50Downsets Green50Sharp Green51PairedTypes Green51SimplexSection
open scoped Classical
namespace Green51SaturationBounds
local notation "F" => ZMod 2
variable {G : Type*} [AddCommGroup G] [Module F G] [Fintype G] [DecidableEq G]

def zeroSets (D : Finset G) := D.powerset.filter (fun T => 2∣T.card ∧ (∑a∈T,a)=0)

private theorem support_eq {n : ℕ} {u v : Cube n} (h : supp u=supp v) : u=v := by
  funext i
  have e := Finset.ext_iff.mp h i
  simp only [supp,mem_filter,mem_univ,true_and] at e
  rcases (show ∀a:F,a=0 ∨ a=1 by decide) (u i) with m|m <;>
    rcases (show ∀a:F,a=0 ∨ a=1 by decide) (v i) with n|n <;> simp_all

private theorem code_count {n : ℕ} (a : Fin n ↪ G) :
    (zeroSets (univ.map a)).card=Fintype.card (augmented a).ker := by
  rw [←card_univ];symm
  apply card_bij (fun (w : (augmented a).ker) _ => (supp w.val).map a)
  · intro w _
    have z := (Green51ShortenedRelations.support_sum a w.val).symm.trans w.property
    refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.map_subset_map.mpr (subset_univ _)),?_,?_⟩
    · rw [card_map]
      simpa only [Prod.fst_sum,Prod.fst_zero,sum_const,nsmul_eq_mul,mul_one,ZMod.natCast_eq_zero_iff]
        using congrArg Prod.fst z
    · simpa only [Prod.snd_sum,Prod.snd_zero,sum_map,Function.comp_apply] using congrArg Prod.snd z
  · intro u _ v _ eq
    exact Subtype.ext (support_eq (Finset.map_injective _ eq))
  · intro T h
    obtain ⟨sub,even,zero⟩ := mem_filter.mp h
    have inc := mem_powerset.mp sub
    let z : Cube n := fun i => if a i∈T then 1 else 0
    have chosen : (supp z).map a=T := by
      ext x;constructor
      · intro hx
        obtain ⟨i,h,rfl⟩ := mem_map.mp hx
        simpa [supp,z] using h
      · intro hx
        obtain ⟨i,_,rfl⟩ := mem_map.mp (inc hx)
        exact mem_map.mpr ⟨i,by simp [supp,z,hx],rfl⟩
    have wt := (card_map a (s:=supp z)).symm.trans (congrArg card chosen)
    have kern : augmented a z=0 := by
      rw [Green51ShortenedRelations.support_sum]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_sum,sum_const,nsmul_eq_mul,mul_one,Prod.fst_zero,wt,ZMod.natCast_eq_zero_iff];exact even
      · rw [←chosen,sum_map] at zero
        simpa only [Prod.snd_sum,Prod.snd_zero] using zero
    exact ⟨⟨z,kern⟩,mem_univ _,chosen⟩

theorem zero_count (D : Finset G) (ne : D.Nonempty) :
    (zeroSets D).card=2^(D.card-1-Module.finrank F (directions D)) := by
  let a : Fin D.card ↪ G := D.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have eq : univ.map a=D := by
    ext x;constructor
    · intro h;obtain ⟨i,_,rfl⟩ := mem_map.mp h;exact (D.equivFin.symm i).property
    · intro h
      exact mem_map.mpr ⟨D.equivFin ⟨x,h⟩,mem_univ _,congrArg Subtype.val (D.equivFin.symm_apply_apply _)⟩
  obtain ⟨x,hx⟩ := ne
  have dim := Green51SixteenOrbits.augmented_rank (D.equivFin ⟨x,hx⟩) a
  have same : univ.image a=D := (map_eq_image ..).symm.trans eq
  rw [same] at dim
  have rr := (augmented a).finrank_range_add_finrank_ker
  rw [show Module.finrank F (Cube D.card)=D.card by simp [Cube]] at rr
  calc
    (zeroSets D).card = Fintype.card (augmented a).ker := (congrArg (fun U : Finset G => (zeroSets U).card) eq.symm).trans (code_count a)
    _ = _ := by rw [Module.card_eq_pow_finrank (K:=F),ZMod.card];congr 1;omega

end Green51SaturationBounds
#print axioms Green51SaturationBounds.zero_count
