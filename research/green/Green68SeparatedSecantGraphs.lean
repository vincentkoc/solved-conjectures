import FormalConjectures.GreensOpenProblems.«68»
import Green68SlopeIntervalSeparation

/-! Sheared parabola segments with separated secant slopes in the affine plane. -/
namespace Green68SeparatedSecantGraphs
open Finset Green68ShearedParabolaChords Green68SlopeIntervalSeparation

abbrev Point (p : ℕ) := Fin 2 → ZMod p
def point (p M i x : ℕ) : Point p := ![(x:ZMod p),ordinate ((2*M*i:ℕ):ZMod p) x]

def graph (p M s : ℕ) : Finset (Point p) :=
  (range s).biUnion fun i => (Icc 1 M).image (point p M i)

theorem on_graph {p M s : ℕ} {P : Point p} (h : P ∈ graph p M s) :
    ∃ i < s, ∃ x ∈ Icc 1 M, point p M i x=P := by
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp h
  exact ⟨i,mem_range.mp hi,mem_image.mp hx⟩

theorem vertical {p M s : ℕ} {S : Finset (Point p)} (hs : S ⊆ graph p M s)
    (v : ZMod p) (h : ∀ P ∈ S, P 0=v) : S.card ≤ s := by
  let use (i : ℕ) : Point p := ![v,ordinate ((2*M*i:ℕ):ZMod p) v]
  have sub : S ⊆ (range s).image use := by
    intro P hP
    obtain ⟨i,hi,x,_,rfl⟩ := on_graph (hs hP)
    have x0 : (x:ZMod p)=v := h _ hP
    exact mem_image.mpr ⟨i,mem_range.mpr hi,by simp [use,point,x0]⟩
  exact (card_le_card sub).trans (card_image_le.trans_eq (card_range _))

theorem sloped {p M s : ℕ} [Fact p.Prime] (mp : M < p) (budget : 2*M*s < p)
    {S : Finset (Point p)} (hs : S ⊆ graph p M s) (a b : ZMod p)
    (h : ∀ P ∈ S, P 1=a*P 0+b) : S.card ≤ s+1 := by
  let branch (i : ℕ) := (sectionAt p M i a b).image (point p M i)
  have sub : S ⊆ (range s).biUnion branch := by
    intro P hP
    obtain ⟨i,hi,x,hx,rfl⟩ := on_graph (hs hP)
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hi,mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h _ hP⟩,rfl⟩⟩
  apply (card_le_card sub).trans
  apply card_biUnion_le.trans
  exact (sum_le_sum (fun (i : ℕ) (_ : i∈range s) => card_image_le (f:=point p M i))).trans
    (total mp budget a b)

theorem line_bound {p M s : ℕ} [Fact p.Prime] (mp : M < p) (budget : 2*M*s < p) :
    Green68.MeetsLinesInAtMost (s+1) (graph p M s) := by
  intro S hs card col
  obtain ⟨o,v,param⟩ := (collinear_iff_exists_forall_eq_smul_vadd (k:=ZMod p) _).mp col
  have coords (P : Point p) (hP : P∈S) : ∃ t : ZMod p,
      P 0=t*v 0+o 0 ∧ P 1=t*v 1+o 1 := by
    obtain ⟨t,ht⟩ := param P hP
    exact ⟨t,congrFun ht 0,congrFun ht 1⟩
  by_cases h0 : v 0=0
  · have bound := vertical hs (o 0) fun P hP => by
      obtain ⟨t,h,_⟩ := coords P hP
      simpa [h0] using h
    omega
  · let a := v 1/v 0
    have slope : a*v 0=v 1 := div_mul_cancel₀ _ h0
    have bound := sloped mp budget hs a (o 1-a*o 0) fun P hP => by
      obtain ⟨t,h,l⟩ := coords P hP
      rw [h,l];linear_combination -t*slope
    omega

#print axioms Green68SeparatedSecantGraphs.Point
#print axioms Green68SeparatedSecantGraphs.point
#print axioms Green68SeparatedSecantGraphs.graph
#print axioms Green68SeparatedSecantGraphs.on_graph
#print axioms Green68SeparatedSecantGraphs.vertical
#print axioms Green68SeparatedSecantGraphs.sloped
#print axioms Green68SeparatedSecantGraphs.line_bound
end Green68SeparatedSecantGraphs
