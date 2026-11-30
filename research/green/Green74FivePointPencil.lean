import Green74MultiplicationQuadricPencil

/-! Two independent plane equations forced by five points in a cap. -/

namespace Green74FivePointPencil

open Module Submodule

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- Expansion of a field multiplication quadric in three coordinates. -/
theorem expand (L : F →ₗ[K] K) (x y z : F) (a b c : K) :
    L ((a • x+b • y+c • z)^2) =
      a^2*L (x^2)+b^2*L (y^2)+c^2*L (z^2)+
        2*a*b*L (x*y)+2*a*c*L (x*z)+2*b*c*L (y*z) := by
  have eq : (a • x+b • y+c • z)^2 =
      a^2 • x^2+b^2 • y^2+c^2 • z^2+
        (2*a*b) • (x*y)+(2*a*c) • (x*z)+(2*b*c) • (y*z) := by
    simp only [Algebra.smul_def,map_mul,map_pow,map_ofNat]
    ring
  simp [eq]

/-- Two sufficiently different projective triples force both surviving
coefficients of a quadric to vanish. -/
theorem coefficients {a b c u v w X Y : K} (two : (2:K) ≠ 0)
    (ha : a ≠ 0) (hu : u ≠ 0) (minor : b*w-c*v ≠ 0)
    (first : 2*a*b*X+2*a*c*Y=0) (second : 2*u*v*X+2*u*w*Y=0) :
    X=0 ∧ Y=0 := by
  have eq₁ : (2*a)*(b*X+c*Y)=0 := by linear_combination first
  have eq₂ : (2*u)*(v*X+w*Y)=0 := by linear_combination second
  have h₁ := (mul_eq_zero.mp eq₁).resolve_left (mul_ne_zero two ha)
  have h₂ := (mul_eq_zero.mp eq₂).resolve_left (mul_ne_zero two hu)
  have k₁ : (b*w-c*v)*X=0 := by linear_combination w*h₁-c*h₂
  have k₂ : (b*w-c*v)*Y=0 := by linear_combination -v*h₁+b*h₂
  exact ⟨(mul_eq_zero.mp k₁).resolve_left minor,(mul_eq_zero.mp k₂).resolve_left minor⟩

/-- In dimension five, the squares of five cap points on a projective plane
cannot all belong to a fixed three-dimensional subspace. -/
theorem five [FiniteDimensional K F] (degree : finrank K F=5) (two : (2:K) ≠ 0)
    (E : Submodule K F) (size : finrank K E ≤ 3) (x y z : F)
    (rank : 3 ≤ finrank K (span K ({x,y,z} : Set F)))
    (a b c u v w : K) (ha : a ≠ 0) (hu : u ≠ 0) (minor : b*w-c*v ≠ 0)
    (hx : x^2 ∈ E) (hy : y^2 ∈ E) (hz : z^2 ∈ E)
    (h₁ : (a • x+b • y+c • z)^2 ∈ E) (h₂ : (u • x+v • y+w • z)^2 ∈ E) :
    False := by
  classical
  let H : Submodule K F := E ⊔ span K {y*z}
  have one : finrank K (span K {y*z}) ≤ 1 := by
    exact (finrank_span_le_card {y*z}).trans (by simp)
  have hH : H ≠ ⊤ := by
    intro eq
    have add := Submodule.finrank_sup_add_finrank_inf_eq E (span K {y*z})
    change finrank K H + _ = _ at add
    rw [eq,finrank_top,degree] at add
    omega
  obtain ⟨L,hn,ann⟩ := H.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hH)
  have vanish {t : F} (h : t ∈ E) : L t=0 := ann ((le_sup_left : E ≤ H) h)
  have hxy := vanish hx
  have hyy := vanish hy
  have hzz := vanish hz
  have hyz : L (y*z)=0 := ann ((le_sup_right : span K {y*z} ≤ H) (subset_span (Set.mem_singleton _)))
  have t₁ := vanish h₁
  have t₂ := vanish h₂
  rw [expand] at t₁ t₂
  simp only [hxy,hyy,hzz,hyz,mul_zero,zero_add,add_zero] at t₁ t₂
  obtain ⟨m₁,m₂⟩ := coefficients two ha hu minor t₁ t₂
  let V := span K ({x,y,z} : Set F)
  have big : finrank K F < 2*finrank K V := by dsimp [V]; omega
  have full := Green74MultiplicationQuadricPencil.products_span V L.ker big (by
    intro l hl r hr
    obtain ⟨i,j,k,rfl⟩ := mem_span_triple.mp hl
    obtain ⟨m,n,o,rfl⟩ := mem_span_triple.mp hr
    change L (_*_) = 0
    simp only [mul_add,add_mul,smul_mul_assoc,mul_smul_comm,map_add,map_smul,
      smul_eq_mul,m₁,m₂,hyz,show L (x*x)=0 by simpa [sq] using hxy,
      show L (y*y)=0 by simpa [sq] using hyy,show L (z*z)=0 by simpa [sq] using hzz,
      show L (y*x)=0 by rwa [mul_comm],show L (z*x)=0 by rwa [mul_comm],
      show L (z*y)=0 by rwa [mul_comm],mul_zero,add_zero])
  exact hn (LinearMap.ker_eq_top.mp full)

end Green74FivePointPencil

#print axioms Green74FivePointPencil.expand
#print axioms Green74FivePointPencil.coefficients
#print axioms Green74FivePointPencil.five
