import HosoyaFrequencyProjection

/-! Integer weights can prioritize separation in a quotient of a rational vector space. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finset
noncomputable section
variable {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]

theorem transverse_integer_weights (s : Finset V) (π : V →ₗ[ℚ] W) :
    ∃ w : V → ℤ, Set.InjOn w (s : Set V) ∧
      (∀ x ∈ s, ∀ y ∈ s, x+y∈s → w (x+y)=w x+w y) ∧
      ∀ u∈s, ∀ v∈s, π u=π v → ∀ a∈s, ∀ b∈s, π a≠π b →
        |w u-w v| < |w a-w b| := by
  classical
  obtain ⟨f,fi,fa⟩ := finite_integer_projection s
  obtain ⟨g,gi,ga⟩ := finite_integer_projection (s.image π)
  let B := 1+∑ x∈s, |f x|
  have bp : 0<B := by
    dsimp [B]
    linarith [sum_nonneg (s:=s) (fun x _ => abs_nonneg (f x))]
  have bounds (x : V) (hx : x∈s) : -B < f x ∧ f x < B := by
    have le : |f x| ≤ ∑ y∈s, |f y| := single_le_sum (fun y _ => abs_nonneg (f y)) hx
    dsimp [B]
    exact ⟨by linarith [neg_le_abs (f x)],by linarith [le_abs_self (f x)]⟩
  let C := 4*B
  let w (x : V) := C*g (π x)+f x
  have gap (a b : V) (ha : a∈s) (hb : b∈s) (h : g (π a)<g (π b)) :
      2*B < w b-w a := by
    have ga1 : g (π a)+1 ≤ g (π b) := by omega
    have mult := mul_le_mul_of_nonneg_left ga1 (show 0≤C by dsimp [C];omega)
    dsimp [w,C] at *
    linarith [(bounds a ha).2,(bounds b hb).1]
  have ginj {a b : V} (ha : a∈s) (hb : b∈s) (ne : π a≠π b) : g (π a)≠g (π b) :=
    gi.ne (mem_image_of_mem π ha) (mem_image_of_mem π hb) ne
  have sep {a b : V} (ha : a∈s) (hb : b∈s) (ne : π a≠π b) : 2*B < |w a-w b| := by
    rcases lt_or_gt_of_ne (ginj ha hb ne) with ab | ba
    · linarith [gap a b ha hb ab,neg_le_abs (w a-w b)]
    · linarith [gap b a hb ha ba,le_abs_self (w a-w b)]
  refine ⟨w,?_,?_,?_⟩
  · intro a ha b hb eq
    by_cases proj : π a=π b
    · apply fi ha hb
      exact add_left_cancel (by simpa only [w,proj] using eq)
    · have far := sep ha hb proj
      simp [eq] at far
      omega
  · intro x hx y hy hxy
    have target := ga (π x) (mem_image_of_mem π hx) (π y) (mem_image_of_mem π hy)
      (by simpa only [←map_add] using mem_image_of_mem π hxy)
    simp only [w,map_add,target,fa x hx y hy hxy]
    ring
  · intro u hu v hv eq a ha b hb ne
    refine lt_trans ?_ (sep ha hb ne)
    have diff : w u-w v=f u-f v := by simp only [w,eq];ring
    rw [diff,abs_lt]
    exact ⟨by linarith [(bounds u hu).1,(bounds v hv).2],
      by linarith [(bounds u hu).2,(bounds v hv).1]⟩

#print axioms transverse_integer_weights
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
