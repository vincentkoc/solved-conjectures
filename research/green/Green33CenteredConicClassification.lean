import Green33AffineConicCharts

/-! Split and nonsplit centered binary quadrics, including empty and singular loci. -/

namespace Green33AffineSecants

variable {F : Type*} [Field F]

private theorem empty_model {S : F×F → Prop} (empty : ¬∃ z, S z) : Model S :=
  vertical_model 0 0 (fun z hz => (empty ⟨z,hz⟩).elim)

private theorem singular (D : F) :
    Model (fun z : F×F => z.1^2-D*z.2^2=0) := by
  by_cases square : ∃ t : F, t^2=D
  · obtain ⟨t,rfl⟩ := square
    let L : Line F := ⟨1,-t,0,Or.inl one_ne_zero⟩
    let K : Line F := ⟨1,t,0,Or.inl one_ne_zero⟩
    refine .lines Frame.identity L K ?_
    intro z hz
    have eq : (z.1-t*z.2)*(z.1+t*z.2)=0 := by
      change z.1^2-t^2*z.2^2=0 at hz
      linear_combination hz
    simpa [L,K,Line.contains,sub_eq_add_neg] using mul_eq_zero.mp eq
  · apply vertical_model 0 0
    intro z hz
    change z.1^2-D*z.2^2=0 at hz
    by_cases y : z.2=0
    · left
      simpa [y] using hz
    exfalso
    apply square
    refine ⟨z.1/z.2,?_⟩
    field_simp
    linear_combination hz

private theorem split (odd : (2:F)≠0) {D K t : F} (d : D≠0) (nz : K≠0) (t2 : t^2=D) :
    Model (fun z : F×F => z.1^2-D*z.2^2=K) := by
  have tn : t≠0 := fun eq => d (by simpa [eq] using t2.symm)
  let M : Frame F := ⟨1,t,1/K,-t/K,0,0,by
    have h : 1*(-t/K)-t*(1/K)=-(2*t)/K := by ring
    rw [h]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero odd tn)) nz⟩
  refine .hyperbola M ?_
  intro z hz
  change z.1^2-D*z.2^2=K at hz
  calc (M.act z).1*(M.act z).2 = (z.1^2-t^2*z.2^2)/K := by simp only [M,Frame.act]; ring
       _ = 1 := by rw [t2,hz,div_self nz]

private theorem nonsplit {D K : F} (nz : K≠0) (ns : ∀ t : F, t^2≠D) :
    Model (fun z : F×F => z.1^2-D*z.2^2=K) := by
  by_cases inhabited : ∃ z : F×F, z.1^2-D*z.2^2=K
  · obtain ⟨v,eq⟩ := inhabited
    let M : Frame F := ⟨v.1/K,-(D*v.2)/K,-v.2/K,v.1/K,0,0,by
      have h : v.1/K*(v.1/K)-(-(D*v.2)/K)*(-v.2/K)=(v.1^2-D*v.2^2)/K^2 := by ring
      rw [h,eq]
      exact div_ne_zero nz (pow_ne_zero _ nz)⟩
    refine .ellipse M D ns ?_
    intro z hz
    change z.1^2-D*z.2^2=K at hz
    calc (M.act z).1^2-D*(M.act z).2^2 = (v.1^2-D*v.2^2)*(z.1^2-D*z.2^2)/K^2 := by
           simp only [M,Frame.act]; ring
         _ = 1 := by rw [eq,hz,←sq,div_self (pow_ne_zero _ nz)]
  · exact empty_model inhabited

theorem centered_model (odd : (2:F)≠0) {D K : F} (d : D≠0) :
    Model (fun z : F×F => z.1^2-D*z.2^2=K) := by
  by_cases nz : K=0
  · subst K;exact singular D
  by_cases square : ∃ t : F, t^2=D
  · obtain ⟨t,h⟩ := square
    exact split odd d nz h
  · exact nonsplit nz (fun t h => square ⟨t,h⟩)

end Green33AffineSecants

#print axioms Green33AffineSecants.centered_model
