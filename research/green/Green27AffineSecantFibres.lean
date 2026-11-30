import Green27RichDirectionPacking

namespace Green27AffineSecantFibres

open Finset

variable {K : Type*} [Field K] [DecidableEq K]

/-- The abscissas of points of the graph in one line of slope `s`. -/
def fibre (A : Finset K) (f : K → K) (s b : K) : Finset K :=
  A.filter fun x => f x - s*x = b

theorem meet (A : Finset K) (f : K → K) {s t : K} (hs : s ≠ t) (b c : K) :
    ((fibre A f s b) ∩ (fibre A f t c)).card ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨h₁,h₂⟩ := mem_inter.mp hx
  obtain ⟨h₃,h₄⟩ := mem_inter.mp hy
  have hx₁ := (mem_filter.mp h₁).2
  have hx₂ := (mem_filter.mp h₂).2
  have hy₁ := (mem_filter.mp h₃).2
  have hy₂ := (mem_filter.mp h₄).2
  have eq : (s-t)*(x-y) = 0 := by linear_combination -hx₁ + hx₂ + hy₁ - hy₂
  exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (sub_ne_zero.mpr hs))

/-- A secant slope occurs when the intercept map identifies two abscissas. -/
def Determined (A : Finset K) (f : K → K) (s : K) : Prop :=
  ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x - s*x = f y - s*y

/-- A point off a line sees each point of that line in a distinct direction. -/
theorem fan (A : Finset K) (f : K → K) (s b : K) {z : K}
    (hz : z ∈ A) (off : f z - s*z ≠ b) :
    ∃ D : Finset K, D.card = (fibre A f s b).card ∧
      ∀ u ∈ D, Determined A f u := by
  let pts := fibre A f s b
  let slope (x : K) := (f x-f z)/(x-z)
  have distinct {x : K} (hx : x ∈ pts) : x ≠ z := by
    rintro rfl
    exact off (mem_filter.mp hx).2
  have line {x : K} (hx : x ∈ pts) : f x - slope x*x = f z - slope x*z := by
    have e := div_mul_cancel₀ (f x-f z) (sub_ne_zero.mpr (distinct hx))
    dsimp [slope]
    linear_combination -e
  refine ⟨pts.image slope,card_image_of_injOn ?_,?_⟩
  · intro x hx y hy eq
    by_contra ne
    have ex := line hx
    have ey := line hy
    rw [← eq] at ey
    have sx := (mem_filter.mp hx).2
    have sy := (mem_filter.mp hy).2
    have prod : (slope x-s)*(x-y)=0 := by linear_combination -ex + ey + sx - sy
    have same := sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_right (sub_ne_zero.mpr ne))
    rw [same] at ex
    exact off (ex.symm.trans sx)
  · intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact ⟨x,(mem_filter.mp hx).1,z,hz,distinct hx,line hx⟩

/-- If every secant has an `h`-point parallel line, a noncollinear graph
has at least the triangular number `h(h+1)/2` of points. -/
theorem rich_graph (A : Finset K) (f : K → K) (h : ℕ)
    (seed : ∃ s, Determined A f s)
    (nonaffine : ∀ s b, ∃ z ∈ A, f z - s*z ≠ b)
    (rich : ∀ s, Determined A f s → ∃ b, h ≤ (fibre A f s b).card) :
    h*(h+1) ≤ 2*A.card := by
  classical
  obtain ⟨s,hs⟩ := seed
  obtain ⟨b,hb⟩ := rich s hs
  obtain ⟨z,hz,off⟩ := nonaffine s b
  obtain ⟨D,hd,hdir⟩ := fan A f s b hz off
  let intercept (i : K) := if hi : i ∈ D then (rich i (hdir i hi)).choose else 0
  apply Green27RichDirectionPacking.quadratic D (fun i => fibre A f i (intercept i)) A h
  · simpa [hd] using hb
  · exact fun _ _ => filter_subset _ _
  · intro i hi
    simpa [intercept,hi] using (rich i (hdir i hi)).choose_spec
  · exact fun _ _ _ _ e => meet A f e _ _

end Green27AffineSecantFibres

#print axioms Green27AffineSecantFibres.fibre
#print axioms Green27AffineSecantFibres.meet
#print axioms Green27AffineSecantFibres.Determined
#print axioms Green27AffineSecantFibres.fan
#print axioms Green27AffineSecantFibres.rich_graph
