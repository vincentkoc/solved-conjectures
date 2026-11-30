import Green85IntervalRectangleProfile

/-! # The largest uniform constant in the interval-fibred Green 85 assertion -/

namespace Green85IntervalSharpConstant

open Set MeasureTheory Green85IntervalOverlap Green85IntervalRectangleCap
  Green85IntervalOptimalCap Green85IntervalDiagonalBand Green85IntervalStripArea
  Green85IntervalRectangleProfile

def works (c : ℝ) : Prop := ∀ A : Set (ℝ × ℝ), admissible A →
  ∃ u v y z : ℝ, corners A u v y z ∧ c*(volume A).toReal^2 ≤ |u-v| * |y-z|

theorem best_constant : IsGreatest {c : ℝ | works c} (1/4) := by
  constructor
  · intro A adm
    obtain ⟨op,hs,ne,fib⟩ := adm
    obtain ⟨u,v,y,z,hc,area⟩ := quarter op hs ne fib
    exact ⟨u,v,y,z,hc,by linarith⟩
  · intro c hc
    by_contra! h
    have cp : 0 < c := by linarith
    let r := (4*c-1)/(8*c)
    have rp : 0 < r := div_pos (by linarith) (by positivity)
    have rt : r ≤ 1 := (div_le_iff₀ (by positivity : 0 < 8*c)).mpr (by linarith)
    have rel : r*(8*c) = 4*c-1 := div_mul_cancel₀ _ (by positivity)
    obtain ⟨u,v,y,z,points,good⟩ := hc (strip r) ⟨strip_open _,strip_box _,strip_nonempty rp,strip_intervals _⟩
    have cap := strip_cap rp.le u v y z points
    rw [strip_mass rp.le rt] at good
    have order : c*(2-r)^2 ≤ 1 := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos rp)).mp
      calc
        _ = c*(2*r-r^2)^2 := by ring
        _ ≤ _ := good.trans cap
        _ = _ := by ring
    nlinarith [mul_nonneg cp.le (sq_nonneg r)]

/-- The pinned rectangle conclusion with the single additional interval-section hypothesis. -/
theorem canonical : ∃ c > (0:ℝ), ∀ A : Set (ℝ × ℝ), IsOpen A →
    A ⊆ Icc 0 1 ×ˢ Icc 0 1 → A.Nonempty →
    (∀ x : ℝ, {y : ℝ | (x,y) ∈ A}.OrdConnected) →
    let α := (volume A).toReal
    ∃ x₁ x₂ y₁ y₂, {(x₁,y₁),(x₂,y₁),(x₂,y₂),(x₁,y₂)} ⊆ A ∧
      c*α^2 ≤ |x₁-x₂| * |y₁-y₂| :=
  ⟨1/4,by norm_num,fun A op hs ne fib => best_constant.1 A ⟨op,hs,ne,fib⟩⟩

end Green85IntervalSharpConstant

#print axioms Green85IntervalSharpConstant.works
#print axioms Green85IntervalSharpConstant.best_constant
#print axioms Green85IntervalSharpConstant.canonical
