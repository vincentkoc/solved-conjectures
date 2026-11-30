import Green76TranslatedRectangleNets

/-! Four coordinate rays and the closed rectangles isolating any choice of them. -/

namespace Green76CardinalRayRectangles

open Finset Green76TranslatedRectangleNets

def ray (i : Fin 4) (r : ℝ) : Point := ![(r,0),(-r,0),(0,r),(0,-r)] i

def site {s : ℕ} (t : Fin 4 × Fin s) := ray t.1 ((t.2.val:ℝ)+1)

def low (S : Finset (Fin 4)) (r : ℝ) : Point :=
  (if 1 ∈ S then -r else 0, if 3 ∈ S then -r else 0)

def high (S : Finset (Fin 4)) (r : ℝ) : Point :=
  (if 0 ∈ S then r else 0, if 2 ∈ S then r else 0)

/-- All and only the selected rays meet this box, through the given radius. -/
theorem mask (S : Finset (Fin 4)) (i : Fin 4) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ray i r ∈ Set.Icc (low S R) (high S R) ↔ i ∈ S := by
  have testP (p : Prop) [Decidable p] : (r ≤ if p then R else 0) ↔ p := by
    by_cases h : p <;> simp [h,hR,not_le.mpr hr]
  have testN (p : Prop) [Decidable p] : ((if p then -R else 0) ≤ -r) ↔ p := by
    by_cases h : p <;> simp [h,hR,not_le.mpr hr]
  have lo0 (p : Prop) [Decidable p] : (if p then -R else 0) ≤ 0 := by
    split <;> linarith
  have hi0 (p : Prop) [Decidable p] : 0 ≤ (if p then R else 0) := by
    split <;> linarith
  have loR (p : Prop) [Decidable p] := (lo0 p).trans hr.le
  have hiR (p : Prop) [Decidable p] := (neg_nonpos.mpr hr.le).trans (hi0 p)
  fin_cases i <;> simp [ray,low,high,Set.mem_Icc,Prod.le_def,testP,testN,lo0,hi0,loR,hiR]

/-- Any box containing points from two different rays contains the origin. -/
theorem common {i j : Fin 4} (ne : i ≠ j) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    {a b : Point} (hx : ray i r ∈ Set.Icc a b) (hz : ray j t ∈ Set.Icc a b) :
    (0:Point) ∈ Set.Icc a b := by
  fin_cases i <;> fin_cases j <;>
    simp_all [ray,Set.mem_Icc,Prod.le_def] <;> constructor <;> linarith

theorem ray_inj (i : Fin 4) : Function.Injective (ray i) := by
  intro r t h
  fin_cases i <;> simpa [ray] using h

theorem site_inj {s : ℕ} : Function.Injective (site (s := s)) := by
  rintro ⟨i,r⟩ ⟨j,t⟩ eq
  have pr : 0 < (r.val:ℝ)+1 := by positivity
  have pt : 0 < (t.val:ℝ)+1 := by positivity
  have rr : (r.val:ℝ)+1 ≤ s := by exact_mod_cast r.isLt
  have rt : (t.val:ℝ)+1 ≤ s := by exact_mod_cast t.isLt
  change ray i ((r.val:ℝ)+1) = ray j ((t.val:ℝ)+1) at eq
  have im := (mask {i} i pr rr).mpr (mem_singleton_self _)
  rw [eq] at im
  have ji := mem_singleton.mp ((mask {i} j pt rt).mp im)
  subst j
  have e : (r.val:ℝ) = t.val := by linarith [ray_inj i eq]
  exact Prod.ext rfl (Fin.ext (Nat.cast_injective e))

/-- The `s` sites on each selected ray form a box section of this size. -/
theorem section_card (s : ℕ) (S : Finset (Fin 4)) :
    ((univ.image (site (s := s))).filter fun x => x ∈ Set.Icc (low S s) (high S s)).card =
      S.card*s := by
  classical
  let T := S ×ˢ (univ : Finset (Fin s))
  have eq : (univ.image (site (s := s))).filter (fun x => x ∈ Set.Icc (low S s) (high S s)) =
      T.image site := by
    ext x
    constructor
    · intro h
      obtain ⟨source,inside⟩ := mem_filter.mp h
      obtain ⟨⟨i,t⟩,_,rfl⟩ := mem_image.mp source
      have sel := (mask S i (show 0 < (t.val:ℝ)+1 by positivity)
        (show (t.val:ℝ)+1 ≤ s by exact_mod_cast t.isLt)).mp inside
      exact mem_image.mpr ⟨_,mem_product.mpr ⟨sel,mem_univ _⟩,rfl⟩
    · intro h
      obtain ⟨⟨i,t⟩,pair,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        (mask S i (by positivity) (show (t.val:ℝ)+1 ≤ s by exact_mod_cast t.isLt)).mpr
          (mem_product.mp pair).1⟩
  rw [eq,card_image_of_injective _ site_inj]
  simp [T]

end Green76CardinalRayRectangles

#print axioms Green76CardinalRayRectangles.ray
#print axioms Green76CardinalRayRectangles.site
#print axioms Green76CardinalRayRectangles.low
#print axioms Green76CardinalRayRectangles.high
#print axioms Green76CardinalRayRectangles.mask
#print axioms Green76CardinalRayRectangles.common
#print axioms Green76CardinalRayRectangles.ray_inj
#print axioms Green76CardinalRayRectangles.site_inj
#print axioms Green76CardinalRayRectangles.section_card
