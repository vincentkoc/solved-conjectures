import Green74SquarefreeQuadraticFibres

/-! Three square-root sites on a projective line must repeat a projective point. -/

namespace Green74SquareRootCap

open Polynomial Module Submodule

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

/-- The subspace of evaluations of polynomials of degree at most two. -/
noncomputable def space (K : Type*) [Field K] [Algebra K F] (t : F) : Submodule K F :=
  (degreeLT K 3).map (aeval t).toLinearMap

theorem rank (t : F) : finrank K (space K t) ≤ 3 := by
  apply (Submodule.finrank_map_le _ _).trans
  rw [finrank_eq_card_basis (degreeLT.basis K 3),Fintype.card_fin]

theorem mem_space (t y : F) : y ∈ space K t ↔
    ∃ P : K[X], P.natDegree ≤ 2 ∧ aeval t P=y := by
  change (∃ P ∈ degreeLT K 3, aeval t P=y) ↔ _
  have iff (P : K[X]) : P ∈ degreeLT K 3 ↔ P.natDegree ≤ 2 := by
    by_cases hp : P=0
    · simp [hp]
    · rw [mem_degreeLT,← natDegree_lt_iff_degree_lt hp]
      omega
  simp_rw [iff]

/-- The square of a site has a squarefree quadratic representative. -/
def Site (K : Type*) [Field K] [Algebra K F] (t x : F) : Prop :=
  ∃ P : K[X], Squarefree P ∧ P.natDegree=2 ∧ x^2=aeval t P

theorem square_mem {t x : F} (h : Site K t x) : x^2 ∈ space K t := by
  obtain ⟨P,_,deg,ev⟩ := h
  exact (mem_space t _).mpr ⟨P,deg.le,ev.symm⟩

theorem scaled_label {t x : F} {P : K[X]} (sf : Squarefree P) (deg : P.natDegree=2)
    {c : K} (cn : c ≠ 0) (eq : x^2=algebraMap K F c*aeval t P) : Site K t x := by
  have unit : IsUnit (C c) := (isUnit_iff_ne_zero.mpr cn).map C
  exact ⟨C c*P,(associated_unit_mul_right _ _ unit).squarefree_iff.mp sf,
    (natDegree_C_mul cn).trans deg,by simpa using eq⟩

theorem smul_site {t x : F} {c : K} (cn : c ≠ 0) (h : Site K t x) :
    Site K t (c • x) := by
  obtain ⟨P,sf,deg,eq⟩ := h
  apply scaled_label sf deg (pow_ne_zero 2 cn)
  simp only [Algebra.smul_def,mul_pow,map_pow,eq]

/-- A third site in the span of two projectively distinct sites is proportional
to one of the two sites. -/
theorem no_third {t x y z : F} (ht : 5 ≤ (minpoly K t).natDegree) (two : (2:K) ≠ 0)
    (sx : Site K t x) (sy : Site K t y) (sz : Site K t z) (xn : x ≠ 0)
    (distinct : ∀ c : K, y ≠ c • x) (inside : z ∈ span K ({x,y} : Set F)) :
    (∃ c : K, z=c • x) ∨ ∃ c : K, z=c • y := by
  obtain ⟨a,b,eq⟩ := mem_span_pair.mp inside
  by_cases an : a=0
  · exact Or.inr ⟨b,by simpa [an] using eq.symm⟩
  by_cases bn : b=0
  · exact Or.inl ⟨a,by simpa [bn] using eq.symm⟩
  have cross : (2*a*b) • (x*y)=z^2-a^2 • x^2-b^2 • y^2 := by
    rw [← eq]
    simp only [Algebra.smul_def,map_mul,map_pow,map_ofNat]
    ring
  have cmem : x*y ∈ space K t := by
    apply ((space K t).smul_mem_iff_of_isUnit (isUnit_iff_ne_zero.mpr
      (mul_ne_zero (mul_ne_zero two an) bn))).mp
    rw [cross]
    exact sub_mem (sub_mem (square_mem sz) ((space K t).smul_mem _ (square_mem sx)))
      ((space K t).smul_mem _ (square_mem sy))
  obtain ⟨Q,dq,eqQ⟩ := (mem_space t _).mp cmem
  obtain ⟨P,sf,dp,ep⟩ := sx
  obtain ⟨R,_,dr,er⟩ := sy
  obtain ⟨c,hc⟩ := Green74SquarefreeQuadraticFibres.proportional ht xn sf dp dq dr.le ep eqQ.symm er
  exact (distinct c (by simpa [Algebra.smul_def] using hc)).elim

end Green74SquareRootCap

#print axioms Green74SquareRootCap.space
#print axioms Green74SquareRootCap.rank
#print axioms Green74SquareRootCap.mem_space
#print axioms Green74SquareRootCap.Site
#print axioms Green74SquareRootCap.square_mem
#print axioms Green74SquareRootCap.scaled_label
#print axioms Green74SquareRootCap.smul_site
#print axioms Green74SquareRootCap.no_third
