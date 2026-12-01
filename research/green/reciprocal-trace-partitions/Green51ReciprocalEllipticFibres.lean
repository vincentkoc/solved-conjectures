import Green51TracePairOrthogonality

/-! # Artin–Schreier fibres and the binary elliptic family -/

open scoped Pointwise

open Finset Green51FibreBalance
open scoped Classical

namespace Green51QuarticElliptic

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem quadratic_fibre (v : K) :
    ((univ.filter (fun y : K => y^2+y=v)).card : ℤ)=1+Green51QuarticGraphs.additive v := by
  classical
  by_cases h : Algebra.trace F K v=0
  · obtain ⟨w,hw⟩ := (Green51GoldForms.absolute_trace_test.2 v).mp h
    have pts : univ.filter (fun y : K => y^2+y=v)={w,w+1} := by
      ext y
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
      constructor
      · intro hy
        have sq : (y-w)*(y-(w+1))=0 := by
          calc _ = (y^2+y)-(w^2+w) := by ring_nf <;> reduce_mod_char!
               _ = 0 := by rw [hy,hw,sub_self]
        rcases mul_eq_zero.mp sq with e|e
        · exact Or.inl (sub_eq_zero.mp e)
        · exact Or.inr (sub_eq_zero.mp e)
      · rintro (rfl|rfl)
        · exact hw
        · calc (w+1)^2+(w+1)=w^2+w := by ring_nf <;> reduce_mod_char!
               _ = _ := hw
    have diff : w≠w+1 := by simp
    simp [pts,diff,h,Green51QuarticGraphs.additive,sign]
  · have pts : univ.filter (fun y : K => y^2+y=v)=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro y mem
      exact h ((Green51GoldForms.absolute_trace_test.2 v).mpr ⟨y,(mem_filter.mp mem).2⟩)
    simp [pts,h,Green51QuarticGraphs.additive,sign]

def binaryCurve (c : K) : WeierstrassCurve K := ⟨1,0,0,0,c^2⟩

theorem discriminant (c : K) : (binaryCurve c).Δ=c^2 := by
  simp only [binaryCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  ring_nf <;> reduce_mod_char!

theorem elliptic {c : K} (nc : c≠0) : (binaryCurve c).IsElliptic :=
  ⟨(discriminant c).symm ▸ isUnit_iff_ne_zero.mpr (pow_ne_zero _ nc)⟩

theorem equation (c x y : K) : (binaryCurve c).toAffine.Equation x y ↔ y^2+x*y=x^3+c^2 := by
  simp [WeierstrassCurve.Affine.equation_iff,binaryCurve]

end Green51QuarticElliptic

#print axioms Green51QuarticElliptic.quadratic_fibre
#print axioms Green51QuarticElliptic.discriminant
#print axioms Green51QuarticElliptic.elliptic
#print axioms Green51QuarticElliptic.equation
