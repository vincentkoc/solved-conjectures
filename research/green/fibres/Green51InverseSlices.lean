import Green51GoldForms
import Green51CubeDerivatives

/-! # A zero slice and three scaled inverse permutations -/

namespace Green51FibreGraphs
open scoped Classical
abbrev TwoLabels := (ZMod 2) × (ZMod 2)
def coefficient {K : Type*} [Field K] (b : K) (j : TwoLabels) : K :=
  if j.1 = 0 then (if j.2 = 0 then 0 else b) else (if j.2 = 0 then 1 else 1+b)
theorem coefficient_ne {K : Type*} [Field K] (b : K) (nb : b ≠ 0) (ns : 1+b ≠ 0)
    {j : TwoLabels} (ne : j ≠ 0) : coefficient b j ≠ 0 := by
  by_cases u : j.1 = 0 <;> by_cases v : j.2 = 0 <;> simp_all [coefficient, Prod.ext_iff]
def inverse_sheet {K : Type*} [Field K] (b : K) (p : K×TwoLabels) : K := coefficient b p.2/p.1

theorem inverse_derivative {K : Type*} [Field K] [CharP K 2] [Algebra F K]
    (Q : K →ₗ[F] F) (image : ∀ z, Q z = 0 → ∃ y : K, y^2+y = z) {a c v : K}
    (ha : a ≠ 0) (hc : c ≠ 0) (hv : v ≠ 0) (hit : Q (c/(a*v)) = 0) :
    ∃ x : K, c/x+c/(x+a) = v := by
  obtain ⟨y, hy⟩ := image _ hit
  have nz : c/(a*v) ≠ 0 := div_ne_zero hc (mul_ne_zero ha hv)
  have prod : y*(y+1) = c/(a*v) := by rw [← hy]; ring
  have py : y ≠ 0 := fun e => nz (by rw [← prod, e, zero_mul])
  have p1 : y+1 ≠ 0 := fun e => nz (by rw [← prod, e, mul_zero])
  have p2 : a*y+a ≠ 0 := by simpa only [mul_add, mul_one] using mul_ne_zero ha p1
  have num : v*((a*y)*(a*y+a)) = c*a := by
    calc
      _ = v*a^2*(y*(y+1)) := by ring
      _ = c*a := by rw [prod]; field_simp
  refine ⟨a*y, ?_⟩
  rw [div_add_div c c (mul_ne_zero ha py) p2]
  apply (div_eq_iff (mul_ne_zero (mul_ne_zero ha py) p2)).2
  rw [num]
  linear_combination (a*y)*(CharTwo.add_self_eq_zero c)

theorem inverse_complete {K : Type*} [Field K] [CharP K 2] [Algebra F K]
    (Q : K →ₗ[F] F) (image : ∀ z, Q z = 0 → ∃ y : K, y^2+y = z)
    (b : K) (nb : b ≠ 0) (no : 1+b ≠ 0) : Complete (inverse_sheet b) := by
  classical
  have surj (c : K) (hc : c ≠ 0) (v : K) : ∃ x : K, c/x = v := ⟨c/v, by simp [hc]⟩
  constructor
  · intro v
    obtain ⟨x, e⟩ := surj 1 one_ne_zero v
    exact ⟨(x, 1, 0), by simpa [inverse_sheet, coefficient] using e⟩
  rintro ⟨a, j⟩ n v
  by_cases e : j = 0
  · subst j
    have ha : a ≠ 0 := fun ha => n (Prod.ext ha rfl)
    by_cases vz : v = 0
    · subst v
      exact ⟨(0, 0), by simp [inverse_sheet, coefficient]⟩
    have get (i : TwoLabels) (ni : i ≠ 0) (hit : Q (coefficient b i/(a*v)) = 0) :
        ∃ x : K×TwoLabels, inverse_sheet b x+inverse_sheet b (x+(a, 0)) = v := by
      obtain ⟨x, ok⟩ := inverse_derivative Q image ha (coefficient_ne b nb no ni) vz hit
      exact ⟨(x, i), by simpa [inverse_sheet] using ok⟩
    by_cases u : Q (1/(a*v)) = 0
    · exact get (1, 0) (by decide) (by simpa [coefficient] using u)
    by_cases t : Q (b/(a*v)) = 0
    · exact get (0, 1) (by decide) (by simpa [coefficient] using t)
    have bin : ∀ x : F, x ≠ 0 → x = 1 := by decide
    apply get (1, 1) (by decide)
    change Q ((1+b)/(a*v)) = 0
    rw [add_div, map_add, bin _ u, bin _ t, CharTwo.add_self_eq_zero]
  · obtain ⟨x, ok⟩ := surj (coefficient b j) (coefficient_ne b nb no e) v
    exact ⟨(x-a, 0), by simpa [inverse_sheet, coefficient] using ok⟩
end Green51FibreGraphs

#print axioms Green51FibreGraphs.TwoLabels
#print axioms Green51FibreGraphs.coefficient
#print axioms Green51FibreGraphs.coefficient_ne
#print axioms Green51FibreGraphs.inverse_sheet
#print axioms Green51FibreGraphs.inverse_derivative
#print axioms Green51FibreGraphs.inverse_complete
