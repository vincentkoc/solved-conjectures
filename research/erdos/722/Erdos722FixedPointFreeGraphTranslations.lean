import Erdos722ScalarGraphInterpolation

/-! A nontrivial field translation has no fixed point. This recovers
the scalar slope of its image even in odd characteristic. -/
namespace Erdos722.QuadraticCircleRigidity
open Set TransversalGrids SublinePencils ScalarGraphTests
variable {S L : Type*} [Field S] [Field L]

theorem translation_slope (e : S ≃ L) (b : L) (aff : ∀ x : S,e (x+1)=1+e x*b) :
    ∀ x : S,e (x+1)=e x+1 := by
  have slope : b=1 := by
    by_contra ne
    have nz : 1-b≠0 := sub_ne_zero.mpr (Ne.symm ne)
    obtain ⟨x,hx⟩ := e.surjective ((1-b)⁻¹)
    have fix : (1-b)⁻¹=1+(1-b)⁻¹*b := by field_simp;ring
    have eq := aff x
    rw [hx,←fix,←hx] at eq
    have bad := e.injective eq
    exact one_ne_zero (add_eq_left.mp bad)
  intro x
  rw [aff,slope,mul_one,add_comm]

theorem arbitrary_scalar_grid (F : Subfield L)
    (g : S → S → L) (grid : gridTests F g) (inj : Function.Injective (fun z : S×S ↦ g z.1 z.2))
    (c : S) (c0 : c≠0) (c1 : c≠1) (a : S) (gen : ∀ x : S,x≠0 → ∃ n : ℕ,a^n=x)
    (shift : straight F (fun x : S ↦ g x (x+1))) (slope : straight F (fun x : S ↦ g x (a*x))) :
    ∃ σ : S ≃+* F,∀ i j : S,g i j=point F (g 0 0) (g 1 0-g 0 0) (g 0 1-g 0 0) (σ i,σ j) := by
  obtain ⟨pi,e,e0,e1,rep⟩ := grid_normal_form F g grid inj c c0 c1
  have graph (T : S → S) (test : straight F (fun x : S ↦ g x (T x))) :=
    graph_interpolation F _ _ _ pi e e0 e1 T (by simpa only [←rep] using test)
  have affine (x : S) : e (x+1)=1+e x*(e (1+1)-1) := by
    simpa only [zero_add,e1] using graph (fun i : S ↦ i+1) shift x
  have plus := translation_slope e (e (1+1)-1) affine
  have times (x : S) : e (a*x)=e a*e x := by
    simpa only [mul_zero,mul_one,e0,sub_zero,zero_add,mul_comm] using graph (fun i : S ↦ a*i) slope x
  obtain ⟨σ,hs⟩ := two_graph_isomorphism e e0 e1 a gen plus times
  exact ⟨σ,fun i j ↦ by rw [hs,hs];exact rep i j⟩


end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.translation_slope
#print axioms Erdos722.QuadraticCircleRigidity.arbitrary_scalar_grid
