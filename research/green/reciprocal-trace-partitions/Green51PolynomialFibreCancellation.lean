import Green51BooleanCubeDegree
import Green51ReciprocalPhaseCancellation
import Green51BooleanFibreCharacters

/-! # Trace cancellation on each fibre of a binary polynomial colouring -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs Green53PolynomialColours
open scoped BigOperators Topology Classical

namespace Green51ReciprocalCubes

variable {V : Type*} [AddCommGroup V] [Module F V] [Fintype V] [Fintype (Module.Dual F V)]

theorem scaled_projection {X : Type*} [Fintype X] (f : X → V) (w : X → ℤ) (v : V) :
    (cellSum f w v:ℝ)/(Fintype.card X:ℝ)=
      (∑ l : Module.Dual F V,(sign (l v):ℝ)*
        (((∑ x : X,w x*sign (l (f x)):ℤ):ℝ)/(Fintype.card X:ℝ)))/(Fintype.card (Module.Dual F V):ℝ) := by
  classical
  have nz : (Fintype.card (Module.Dual F V):ℝ)≠0 := by exact_mod_cast Fintype.card_ne_zero
  have e : (Fintype.card (Module.Dual F V):ℝ)*(cellSum f w v:ℝ)=
      ∑ l : Module.Dual F V,(sign (l v):ℝ)*((∑ x : X,w x*sign (l (f x)):ℤ):ℝ) := by
    exact_mod_cast fibre_projection f w v
  simp_rw [←mul_div_assoc]
  rw [←sum_div,←e]
  by_cases empty : (Fintype.card X:ℝ)=0
  · simp [empty]
  · field_simp [empty,nz] <;> ring

theorem fibre_vanishes (d : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, CharP (K n) 2]
    [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (P : ∀ n,K n → V)
    (degrees : ∀ n (l : Module.Dual F V), Degree d (fun x => l (P n x))) (v : V) :
    Tendsto (fun n => (cellSum (P n) (fun x => additive (c n*x⁻¹)) v:ℝ)/(Fintype.card (K n):ℝ))
      atTop (𝓝 0) := by
  classical
  simp_rw [scaled_projection]
  have single (l : Module.Dual F V) := uniform_phase_cancellation d K grow c nonzero
    (fun n x => sign (l (P n x))) (fun n => boolean_flat d _ (degrees n l))
  have sm : Tendsto (fun n => ∑ l : Module.Dual F V,(sign (l v):ℝ)*
      (((∑ x : K n,additive (c n*x⁻¹)*sign (l (P n x)):ℤ):ℝ)/(Fintype.card (K n):ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,sum_const_zero] using
      (tendsto_finsetSum univ (fun l _ => (tendsto_const_nhds (x := (sign (l v):ℝ))).mul (single l)))
  simpa only [zero_div] using sm.div_const (Fintype.card (Module.Dual F V):ℝ)

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.scaled_projection
#print axioms Green51ReciprocalCubes.fibre_vanishes
