import Green74FivePointPencil
import Green74SquareRootCap

/-! The square-root cap meets each projective plane in at most four points. -/

namespace Green74ProjectivePlaneCap

open Module Submodule Green74SquareRootCap

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The three abscissas as a coordinate basis for their linear span. -/
theorem span_three {x y z : F} (zn : z ≠ 0) (yz : ∀ c : K, y ≠ c • z)
    (outside : x ∉ span K ({y,z} : Set F)) :
    finrank K (span K ({x,y,z} : Set F))=3 := by
  have last : LinearIndependent K ![y,z] :=
    linearIndependent_fin2.mpr ⟨zn,fun c => (yz c).symm⟩
  have all : LinearIndependent K ![x,y,z] := by
    apply linearIndependent_finCons.mpr
    exact ⟨last,by simpa [Set.pair_comm y z] using outside⟩
  have ranges : Set.range ![x,y,z] = ({x,y,z} : Set F) := by
    ext h
    constructor
    · rintro ⟨i,rfl⟩
      fin_cases i <;> simp
    · intro hh
      rcases hh with rfl|rfl|rfl
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
      · exact ⟨2,rfl⟩
  rw [← ranges]
  exact (finrank_span_eq_card all).trans (Fintype.card_fin 3)

/-- Normal coordinates of two additional points in the span of three
noncollinear sites satisfy the required two-row minor test. -/
theorem minor {x y z g h : F} {a b c u v w : K}
    (eg : a • x+b • y+c • z=g) (eh : u • x+v • y+w • z=h)
    (gx : g ∉ span K ({y,z} : Set F)) (gy : g ∉ span K ({x,z} : Set F))
    (hx : h ∉ span K ({y,z} : Set F)) (hg : h ∉ span K ({x,g} : Set F)) :
    a ≠ 0 ∧ u ≠ 0 ∧ b*w-c*v ≠ 0 := by
  have bn : b ≠ 0 := by
    rintro rfl
    exact gy (mem_span_pair.mpr ⟨a,c,by simpa using eg⟩)
  refine ⟨fun e => gx (mem_span_pair.mpr ⟨b,c,by simpa [e] using eg⟩),
    fun e => hx (mem_span_pair.mpr ⟨v,w,by simpa [e] using eh⟩),?_⟩
  intro zero
  have e₁ : v/b*b=v := div_mul_cancel₀ v bn
  have e₂ : v/b*c=w := by field_simp; linear_combination -zero
  apply hg
  refine mem_span_pair.mpr ⟨u-(v/b)*a,v/b,?_⟩
  rw [← eg,← eh,smul_add,smul_add,sub_smul,smul_smul,smul_smul,smul_smul,e₁,e₂]
  abel

/-- Five pairwise projectively distinct sites cannot fit in a three-dimensional
linear subspace of the degree-five field extension. -/
theorem excludes [FiniteDimensional K F] (degree : finrank K F=5)
    {t : F} (ht : 5 ≤ (minpoly K t).natDegree) (two : (2:K) ≠ 0)
    (v : Fin 5 → F) (site : ∀ i, Site K t (v i)) (nz : ∀ i, v i ≠ 0)
    (sep : ∀ i j, i ≠ j → ∀ c : K, v i ≠ c • v j)
    (U : Submodule K F) (bound : finrank K U ≤ 3) (inside : ∀ i, v i ∈ U) : False := by
  have triple (i j l : Fin 5) (ij : i ≠ j) (il : i ≠ l) (jl : j ≠ l) :
      v i ∉ span K ({v j,v l} : Set F) := by
    intro belongs
    obtain ⟨c,e⟩|⟨c,e⟩ := no_third ht two (site j) (site l) (site i) (nz j)
      (sep l j jl.symm) belongs
    · exact sep i j ij c e
    · exact sep i l il c e
  let V := span K ({v 0,v 1,v 2} : Set F)
  have vr : finrank K V=3 := span_three (nz 2) (sep 1 2 (by decide))
    (triple 0 1 2 (by decide) (by decide) (by decide))
  have sub : V ≤ U := by
    apply span_le.mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl <;> apply inside
  have equal := Submodule.eq_of_le_of_finrank_le sub (bound.trans_eq vr.symm)
  have coord (i : Fin 5) : v i ∈ V := equal ▸ inside i
  obtain ⟨a,b,c,eg⟩ := mem_span_triple.mp (coord 3)
  obtain ⟨u,r,w,eh⟩ := mem_span_triple.mp (coord 4)
  obtain ⟨an,un,det⟩ := minor eg eh (triple 3 1 2 (by decide) (by decide) (by decide))
    (triple 3 0 2 (by decide) (by decide) (by decide))
    (triple 4 1 2 (by decide) (by decide) (by decide))
    (triple 4 0 3 (by decide) (by decide) (by decide))
  exact Green74FivePointPencil.five degree two (space K t) (rank t) _ _ _ vr.ge
    a b c u r w an un det (square_mem (site 0)) (square_mem (site 1)) (square_mem (site 2))
    (eg ▸ square_mem (site 3)) (eh ▸ square_mem (site 4))

end Green74ProjectivePlaneCap

#print axioms Green74ProjectivePlaneCap.span_three
#print axioms Green74ProjectivePlaneCap.minor
#print axioms Green74ProjectivePlaneCap.excludes
