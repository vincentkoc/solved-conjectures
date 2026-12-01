import FormalConjectures.GreensOpenProblems.«75»

/-! A generic sheared abscissa and the signed pencil of slopes about a pivot. -/
noncomputable section
namespace Green75AffineSlopeCoordinates
open Finset
abbrev Point := ℝ × ℝ
def abscissa (a : ℝ) (p : Point) : ℝ := p.1+a*p.2
def slope (a : ℝ) (p q : Point) : ℝ := (q.2-p.2)/(abscissa a q-abscissa a p)
def lineThrough (a : ℝ) (p : Point) (t : ℝ) : ℝ × ℝ := (t,p.2-t*abscissa a p)
def lies (a : ℝ) (L : ℝ × ℝ) (x : Point) : Prop := x.2=L.1*abscissa a x+L.2

theorem generic (X : Finset Point) : ∃ a : ℝ, Set.InjOn (abscissa a) (X : Set Point) := by
  classical
  let bad := (X ×ˢ X).image fun (p,q) => (q.1-p.1)/(p.2-q.2)
  obtain ⟨a,away⟩ := Infinite.exists_notMem_finset bad
  refine ⟨a,fun p hp q hq eqn => ?_⟩
  change p.1+a*p.2=q.1+a*q.2 at eqn
  by_cases ey : p.2=q.2
  · exact Prod.ext (by simpa [ey] using eqn) ey
  · exact False.elim (away (mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,
      ((eq_div_iff (sub_ne_zero.mpr ey)).mpr (by linarith)).symm⟩))

theorem slope_lies {a : ℝ} {p q : Point} (ne : abscissa a q ≠ abscissa a p) (t : ℝ) :
    slope a p q=t ↔ lies a (lineThrough a p t) q := by
  change (q.2-p.2)/(abscissa a q-abscissa a p)=t ↔ q.2=t*abscissa a q+(p.2-t*abscissa a p)
  rw [div_eq_iff (sub_ne_zero.mpr ne)]
  constructor <;> intro h <;> linarith

theorem cross_factor {a : ℝ} {p q x : Point} (nq : abscissa a q ≠ abscissa a p)
    (nx : abscissa a x ≠ abscissa a p) :
    Green75.cross p q x=(abscissa a q-abscissa a p)*(abscissa a x-abscissa a p)*
      (slope a p x-slope a p q) := by
  unfold slope
  field_simp [sub_ne_zero.mpr nq,sub_ne_zero.mpr nx]
  simp only [Green75.cross,abscissa]
  ring

def sgn (x : ℝ) : ℤ := if 0<x then 1 else if x<0 then -1 else 0

theorem sgn_product (x y : ℝ) : sgn (x*y)=sgn x*sgn y := by
  rcases lt_trichotomy x 0 with hx|rfl|hx
  · rcases lt_trichotomy y 0 with hy|rfl|hy
    · simp [sgn,hx,hx.not_gt,hy,hy.not_gt,mul_pos_of_neg_of_neg hx hy]
    · simp [sgn]
    · have h := mul_neg_of_neg_of_pos hx hy
      simp [sgn,hx,hx.not_gt,hy,h,h.not_gt]
  · simp [sgn]
  · rcases lt_trichotomy y 0 with hy|rfl|hy
    · have h := mul_neg_of_pos_of_neg hx hy
      simp [sgn,hx,hy,hy.not_gt,h,h.not_gt]
    · simp [sgn]
    · simp [sgn,hx,hy,mul_pos hx hy]

theorem sgn_difference (x y : ℝ) : sgn (x-y)=if y<x then 1 else if x<y then -1 else 0 := by
  simp [sgn]

theorem abs_sgn {x : ℝ} (ne : x≠0) : |sgn x|=1 := by
  rcases lt_or_gt_of_ne ne with h|h <;> simp [sgn,h,h.not_gt]

theorem imbalance_sum (X : Finset Point) (p q : Point) :
    Green75.imbalance X p q=|∑ x ∈ X, sgn (Green75.cross p q x)| := by
  classical
  unfold Green75.imbalance Green75.leftCount Green75.rightCount
  congr 1
  have atx (x : Point) : sgn (Green75.cross p q x)=
      (if 0<Green75.cross p q x then (1:ℤ) else 0) - (if Green75.cross p q x<0 then 1 else 0) := by
    rcases lt_trichotomy (Green75.cross p q x) 0 with h|h|h
    · simp [sgn,h,h.not_gt]
    · simp [sgn,h]
    · simp [sgn,h,h.not_gt]
  simp_rw [atx,sum_sub_distrib]
  simp

#print axioms Green75AffineSlopeCoordinates.Point
#print axioms Green75AffineSlopeCoordinates.abscissa
#print axioms Green75AffineSlopeCoordinates.slope
#print axioms Green75AffineSlopeCoordinates.lineThrough
#print axioms Green75AffineSlopeCoordinates.lies
#print axioms Green75AffineSlopeCoordinates.generic
#print axioms Green75AffineSlopeCoordinates.slope_lies
#print axioms Green75AffineSlopeCoordinates.cross_factor
#print axioms Green75AffineSlopeCoordinates.sgn
#print axioms Green75AffineSlopeCoordinates.sgn_product
#print axioms Green75AffineSlopeCoordinates.sgn_difference
#print axioms Green75AffineSlopeCoordinates.abs_sgn
#print axioms Green75AffineSlopeCoordinates.imbalance_sum
end Green75AffineSlopeCoordinates
