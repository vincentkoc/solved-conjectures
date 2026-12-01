import Erdos722ArtinSchreierChartCounts

/-! Restrict the elliptic binary-form coefficients to an affine line.
Artin–Schreier translates preserve the coefficient coset. -/
namespace Erdos722.EllipsePencil
open Finset InversivePacking
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [CharP K 2] in
theorem coefficient_member (v : K) : v∈coefficients K ↔ ∃ u : K, coefficient u=v := by
  classical
  simp [coefficients]

theorem coefficient_shift (v z : K) : v+z^2+z∈coefficients K ↔ v∈coefficients K := by
  rw [coefficient_member,coefficient_member]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨u+z,?_⟩
    have add : coefficient (u+z)=coefficient u+z^2+z := by
      unfold coefficient;ring_nf;reduce_mod_char!
    rw [add,hu]
    ring_nf
    reduce_mod_char!
  · rintro ⟨u,rfl⟩
    refine ⟨u+z,?_⟩
    unfold coefficient
    ring_nf
    reduce_mod_char!

theorem linear_count {w : K} (hw : w≠0) :
    2*(univ.filter (fun x : K ↦ w*x∈coefficients K)).card=Fintype.card K := by
  classical
  let e : K ≃ K := (Equiv.mulLeft₀ w hw)
  have eq : (univ.filter (fun x : K ↦ w*x∈coefficients K)).map e.toEmbedding=coefficients K := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    simp [e,hw]
  have sizes := congrArg Finset.card eq
  rw [card_map] at sizes
  exact (congrArg (2*·) sizes).trans twice_coefficients

theorem quadratic_count {a b r : K} (hr : r^2=a) (hne : b+r≠0) :
    2*(univ.filter (fun x : K ↦ a*x^2+b*x∈coefficients K)).card=Fintype.card K := by
  classical
  have eq (x : K) : a*x^2+b*x=(b+r)*x+(r*x)^2+r*x := by
    rw [←hr]
    ring_nf
    reduce_mod_char!
  simpa only [eq,coefficient_shift] using (linear_count hne)

#print axioms coefficient_member
#print axioms coefficient_shift
#print axioms linear_count
#print axioms quadratic_count
end Erdos722.EllipsePencil
