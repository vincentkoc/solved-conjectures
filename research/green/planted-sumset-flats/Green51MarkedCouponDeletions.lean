import Green51CouponSubsetMoment
import Green51MultipleBlockBounds

/-! # Seeing all but a prescribed number of labels in independent cells -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51PlantedSumsetFlats
open scoped Classical
variable {I A L : Type*} [Fintype I] [Fintype A] [DecidableEq L]

noncomputable def near_marks (I : Type*) [Fintype I] (g : A→Finset L) (T : Finset L) (l : ℕ) : Finset (I→A) :=
  univ.filter fun f => T.card-l ≤ (observed (observed_marks g) (T.image some) f).card

theorem near_mark_count (g : A→Finset L) (T : Finset L) (l j : ℕ) (ap : 0<Fintype.card A)
    (four : Fintype.card I=j*4)
    (budget : ∀ z∈T, Fintype.card I*(univ.filter fun a => z∈g a).card ≤ 2*Fintype.card A) :
    (near_marks I g T l).card * 32^T.card ≤ (2^l*31^T.card)*Fintype.card A^Fintype.card I := by
  classical
  let V := T.image some
  have size : V.card=T.card := card_image_of_injective _ (Option.some_injective L)
  have hits (S : Finset (Option L)) (sub : S⊆V) :
      (univ.filter fun f : I→A => S⊆observed_marks g f).card*16^S.card ≤ 15^S.card*Fintype.card (I→A) := by
    have r := sparse_coupons (I:=I) (mark_label g) S j four ap (by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp (sub hx)
      refine (Nat.mul_le_mul_left _ (card_le_card ?_)).trans (budget z hz)
      intro a ha
      exact mem_filter.mpr ⟨mem_univ _,mark_mem (mem_filter.mp ha).2⟩)
    have eq : (univ.filter fun f : I→A => S⊆observed_marks g f) = Green51RectangularGraphFlats.hits I (mark_label g) S := by
      ext f
      constructor <;> intro hf <;> apply mem_filter.mpr <;> exact ⟨mem_univ _,(mem_filter.mp hf).2⟩
    rw [eq,Fintype.card_fun]
    simpa only [Nat.mul_comm (16^S.card)] using r
  have r := proximity_count (observed_marks g) V (T.card-l) hits
  rw [size,Fintype.card_fun] at r
  change (near_marks I g T l).card*2^(T.card-l)*16^T.card ≤ 31^T.card*Fintype.card A^Fintype.card I at r
  have pow : 2^T.card ≤ 2^(T.card-l)*2^l := by rw [←pow_add];apply Nat.pow_le_pow_right (by decide);omega
  calc _ = (near_marks I g T l).card*(2^T.card*16^T.card) := by rw [←mul_pow]; norm_num
       _ ≤ (near_marks I g T l).card*((2^(T.card-l)*2^l)*16^T.card) := by gcongr
       _ = ((near_marks I g T l).card*2^(T.card-l)*16^T.card)*2^l := by ring
       _ ≤ _ := by simpa only [mul_assoc,mul_left_comm,mul_comm] using Nat.mul_le_mul_right (2^l) r

theorem near_mark_fraction (g : A→Finset L) (T : Finset L) (l j : ℕ) (ap : 0<Fintype.card A)
    (four : Fintype.card I=j*4)
    (budget : ∀ z∈T, Fintype.card I*(univ.filter fun a => z∈g a).card ≤ 2*Fintype.card A) :
    ((near_marks I g T l).card:ℝ)/(Fintype.card A:ℝ)^Fintype.card I ≤
      (2:ℝ)^l*(31/32:ℝ)^T.card := by
  have r := near_mark_count g T l j ap four budget
  rw [div_pow,←mul_div_assoc,div_le_div_iff₀ (pow_pos (by exact_mod_cast ap) _) (by positivity)]
  exact_mod_cast r

end Green51PlantedSumsetFlats

#print axioms Green51PlantedSumsetFlats.near_marks
#print axioms Green51PlantedSumsetFlats.near_mark_count
#print axioms Green51PlantedSumsetFlats.near_mark_fraction
