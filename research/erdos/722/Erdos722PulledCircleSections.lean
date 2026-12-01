import Erdos722VerticalAffineCharts

/-! The pullback along a vertical chart gives a block design on the original
label set. Its blocks through infinity are insensitive to the graph. -/
namespace Erdos722.InversivePacking
open Finset OvoidSections
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem chart_circle (N : K → K → K) (t : Kˣ) (u : K) (B : Finset (Label K)) :
    circle (pulled N t u) B ↔ circle N ((vertical t u).finsetCongr B) := by
  classical
  let e := vertical t u
  have mem (z : Label K) : e z∈e.finsetCongr B ↔ z∈B := by simp [Equiv.finsetCongr_apply]
  constructor
  · rintro ⟨size,c,a,b,w,eq⟩
    refine ⟨by simpa using size,c,a-(b/t)*u,b/t,w,?_⟩
    ext j
    obtain ⟨z,rfl⟩ := e.surjective j
    change e z∈e.finsetCongr B ↔ _
    rw [mem,eq,mem_cut,mem_cut,chart_plane]
    have b' : b/(t:K)*t=b := div_mul_cancel₀ _ t.ne_zero
    rw [sub_add_cancel,b']
  · rintro ⟨size,c,a,b,w,eq⟩
    refine ⟨by simpa using size,c,a+b*u,b*t,w,?_⟩
    ext z
    rw [←mem,eq,mem_cut,mem_cut]
    exact chart_plane N t u c a b w z

theorem chart_design (N : K → K → K) (t : Kˣ) (u : K)
    (d : (design N).IsBlockDesign 3 (Fintype.card K+1)) :
    (design (pulled N t u)).IsBlockDesign 3 (Fintype.card K+1) := by
  classical
  let e := vertical t u
  have h := PointedProduct.relabel_design e.symm d
  have eq : design (pulled N t u)=(design N).image e.symm.finsetCongr := by
    ext B
    have member (F : K → K → K) (S : Finset (Label K)) : S∈design F ↔ circle F S := by simp [design]
    change B∈design (pulled N t u) ↔ B∈(design N).image e.finsetCongr.symm
    constructor
    · intro hB
      exact mem_image.mpr ⟨e.finsetCongr B,(member _ _).mpr ((chart_circle N t u B).mp ((member _ _).mp hB)),
        e.finsetCongr.symm_apply_apply B⟩
    · intro hB
      obtain ⟨A,ha,rfl⟩ := mem_image.mp hB
      apply (member _ _).mpr ((chart_circle N t u _).mpr ?_)
      change circle N (e.finsetCongr (e.finsetCongr.symm A))
      rw [e.finsetCongr.apply_symm_apply]
      exact (member _ _).mp ha
  rwa [eq]

#print axioms chart_circle
#print axioms chart_design
end Erdos722.InversivePacking
