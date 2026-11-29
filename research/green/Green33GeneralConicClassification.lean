import Green33CenteredConicClassification

/-! Classification uses invertible affine changes and includes constant,
linear, reducible and empty equations. Only the zero polynomial is excluded. -/

namespace Green33AffineSecants

variable {F : Type*} [Field F]

private theorem vertical_square (H : F) : Model (fun z : F×F => z.1^2=H) := by
  by_cases sqr : ∃ u : F, u^2=H
  · obtain ⟨u,rfl⟩ := sqr
    apply vertical_model u (-u)
    intro z hz
    exact sq_eq_sq_iff_eq_or_eq_neg.mp hz
  · exact vertical_model 0 0 (fun z hz => (sqr ⟨z.1,hz⟩).elim)

private theorem completed (odd : (2:F)≠0) (D E H : F) :
    Model (fun z : F×F => z.1^2=D*z.2^2+E*z.2+H) := by
  by_cases d : D=0
  · subst D
    by_cases e : E=0
    · subst E
      simpa using vertical_square H
    let M : Frame F := ⟨1,0,0,E,0,H,by simpa using e⟩
    refine .parabola M ?_
    intro z hz
    simpa [Frame.act,M] using hz.symm
  let q := E/(2*D)
  let M : Frame F := ⟨1,0,0,1,0,q,by simp⟩
  have shift : (2*D)*q=E := by dsimp [q];field_simp
  apply Model.pull M _ (centered_model (K:=H-D*q^2) odd d)
  intro z hz
  change z.1^2=D*z.2^2+E*z.2+H at hz
  simp only [Frame.act,M,one_mul,zero_mul,zero_add,add_zero]
  linear_combination hz-z.2*shift

private theorem leading (odd : (2:F)≠0) (Q : Equation F) (ha : Q.xx≠0) :
    Model (fun z => Q.eval z=0) := by
  let M : Frame F := ⟨2*Q.xx,Q.xy,0,1,Q.x,0,by simpa using mul_ne_zero odd ha⟩
  apply Model.pull M _ (completed odd (Q.xy^2-4*Q.xx*Q.yy)
    (2*Q.xy*Q.x-4*Q.xx*Q.y) (Q.x^2-4*Q.xx*Q.c))
  intro z hz
  dsimp [Frame.act,M,Equation.eval] at *
  linear_combination 4*Q.xx*hz

/-- Every nonzero quadratic equation over a field of characteristic different
from two has one of the stated affine charts or lies on two lines. -/
theorem classify (odd : (2:F)≠0) (Q : Equation F) (hq : Q.Nonzero) :
    Model (fun z => Q.eval z=0) := by
  by_cases a : Q.xx=0
  · by_cases c : Q.yy=0
    · by_cases b : Q.xy=0
      · by_cases lin : Q.x≠0 ∨ Q.y≠0
        · let L : Line F := ⟨Q.x,Q.y,-Q.c,lin⟩
          refine .lines Frame.identity L L (fun z hz => Or.inl ?_)
          simpa [L,Line.contains,Equation.eval,a,b,c,eq_neg_iff_add_eq_zero] using hz
        · push Not at lin
          have cn : Q.c≠0 := by simpa [Equation.Nonzero,a,b,c,lin.1,lin.2] using hq
          apply vertical_model 0 0
          intro z hz
          exact (cn (by simpa [Equation.eval,a,b,c,lin.1,lin.2] using hz)).elim
      · let T : Equation F := ⟨Q.xy,Q.xy,0,Q.x+Q.y,Q.y,Q.c⟩
        let M : Frame F := ⟨1,0,-1,1,0,0,by simp⟩
        apply Model.pull M _ (leading odd T b)
        intro z hz
        simp only [Equation.eval,Frame.act,M,T,a,c] at *
        linear_combination hz
    · let T : Equation F := ⟨Q.yy,Q.xy,Q.xx,Q.y,Q.x,Q.c⟩
      let M : Frame F := ⟨0,1,1,0,0,0,by simp⟩
      apply Model.pull M _ (leading odd T c)
      intro z hz
      simp only [Frame.act,M,T,Equation.eval] at *
      linear_combination hz
  · exact leading odd Q a

end Green33AffineSecants

#print axioms Green33AffineSecants.classify
