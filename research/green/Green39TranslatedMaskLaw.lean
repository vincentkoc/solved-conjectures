import Green39ThinExpansionHoles
import Green39RegularReadFamilies

/-! # A regular-read probability bound for translates of an arbitrary test window -/

open Finset Real Green39PackedOffsetShadows Green39ThinExpansionHoles Green39SparseWindowMass
open Green39WeightedSubsetAverage Green39IndependentHitting
open scoped Classical Pointwise

namespace Green39TranslatedMaskLaw

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def passes (W F : Finset G) (r : ℕ) (A : Finset G) : Prop :=
  ∀ y : G, ¬sparse (lens y F) r (centres A W y)

theorem incidence {x y : G} {W : Finset G} : x∈lens y W ↔ y∈shift x W := by
  rw [lens_iff]
  constructor
  · intro h
    exact mem_image.mpr ⟨y-x,h,by change x+(y-x)=y;abel⟩
  · intro h
    obtain ⟨v,hv,rfl⟩ := mem_image.mp h
    simpa only [add_sub_cancel_left] using hv

theorem regular (W F : Finset G) (nz : 0<W.card) (sub : F⊆W) (r : ℕ)
    {s t η : ℝ} (sp : 0<s) (tp : 0<t) (norm : s+t=1)
    (mass : η ≤ ((F.card.choose r:ℕ):ℝ)*s^r*t^(W.card-r)) :
    avg s t univ (fun A => mark (passes W F r A)) ≤
      exp (-η*((Fintype.card G:ℝ)/W.card)) := by
  classical
  let w := (W.card:ℝ)⁻¹
  have pos : 0<(W.card:ℝ) := by exact_mod_cast nz
  have wp : 0<w := inv_pos.mpr pos
  let g := fun y (A : Finset G) => mark (¬sparse (lens y F) r (centres A W y))
  have reads (x y : G) (h : y∉shift x W) (A : Finset G) : g y (insert x A)=g y A := by
    dsimp [g,centres]
    rw [insert_inter_of_notMem (fun hx => h (incidence.mp hx))]
  have bound := Green39RegularReadFamilies.product_bound (fun x => shift x W) sp tp norm wp
    (fun x => by rw [size_shift];exact mul_inv_cancel₀ pos.ne') univ g (fun _ _ => nonneg_mark _) reads
  have id (A : Finset G) : mark (passes W F r A)=∏ y, (g y A)^w := by
    by_cases yes : passes W F r A
    · have each (y : G) : ¬sparse (lens y F) r (centres A W y) := yes y
      simp [mark,g,yes,each]
    · have neg : ¬∀ y : G, ¬sparse (lens y F) r (centres A W y) := yes
      obtain ⟨y,failed⟩ := not_forall.mp neg
      rw [mark,if_neg yes]
      symm
      exact prod_eq_zero (mem_univ y) (by simp [g,mark,failed,zero_rpow wp.ne'])
  simp_rw [id]
  have nn (y) : 0≤avg s t univ (g y) := by
    unfold avg
    exact sum_nonneg fun _ _ => mul_nonneg (by positivity) (nonneg_mark _)
  have per (y : G) : (avg s t univ (g y))^w ≤ exp (-η*w) := by
    have a := absent norm sp.le tp.le (univ : Finset G) (lens y W) (lens y F)
      (subset_univ _) (image_subset_image sub) r
    simp only [size_lens] at a
    have e : 1-η ≤ exp (-η) := by linarith only [add_one_le_exp (-η)]
    rw [exp_mul]
    exact rpow_le_rpow (nn y) ((a.trans (sub_le_sub_left mass 1)).trans e) wp.le
  refine (bound.trans (prod_le_prod (s:=univ) (fun y _ => rpow_nonneg (nn y) _) (fun y _ => per y))).trans_eq ?_
  rw [prod_const,card_univ,←exp_nat_mul]
  congr 1
  dsimp [w]
  ring

#print axioms incidence
#print axioms regular

end Green39TranslatedMaskLaw
