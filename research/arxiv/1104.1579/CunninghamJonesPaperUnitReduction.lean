import CunninghamJonesDecodedUnitEquations
/-! Jones's Conjecture 4.1 in its original parameter range, reduced to explicit unit equations. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial
noncomputable section

/-- For positive k this is 2 times the ceiling of (k+1)/2 plus one. -/
def parameter (k : ℕ) := 2*((k+2)/2)+1

def PaperConjecture : Prop := ∀ k : ℕ,0<k → ∀ j : ℕ,parameter k-k≤j →
  (Irreducible ((jonesSumPolynomial (jonesConstant (parameter k)) j).map (Int.castRingHom ℚ)) ↔ j≠parameter k)

theorem prescribed_degree_reducible {t : ℕ} (ht : 3≤t) (odd : Odd t) :
    ¬Irreducible ((jonesSumPolynomial (jonesConstant t) t).map (Int.castRingHom ℚ)) := by
  intro irr
  have hr:=(jones_rational_root_iff t t ht odd (by omega) (by nlinarith) (-2)).mpr ⟨rfl,rfl⟩
  have hd:=degree_eq_one_of_irreducible_of_root irr hr
  have nd:=natDegree_eq_of_degree_eq_some hd
  rw [natDegree_map_eq_of_injective Int.cast_injective,(jonesSumPolynomial_shape _ _).1] at nd
  change t=1 at nd
  omega

theorem paper_iff_no_exceptions : PaperConjecture ↔ ∀ j : ℕ,2≤j → exceptions j=∅ := by
  constructor
  · intro paper j min
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨odd,ge,ne,red⟩
    obtain ⟨s,ts⟩:=odd
    have par : parameter (t-2)=t := by unfold parameter;omega
    have h:=paper (t-2) (by omega) j (by rw [par];omega)
    rw [par] at h
    exact red (h.mpr ne)
  · intro he k hk j lo
    have eq : parameter k=2*((k+2)/2)+1:=rfl
    have ht : 3≤parameter k:=by omega
    have odd : Odd (parameter k):=⟨(k+2)/2,eq⟩
    have min : 2≤j:=by omega
    constructor
    · intro irr same
      subst j
      exact prescribed_degree_reducible ht odd irr
    · intro ne
      by_contra red
      have ex : parameter k∈exceptions j:=⟨odd,ht,ne,red⟩
      rw [he j min] at ex
      exact ex

theorem jones_conjecture_iff_unit_tests :
    PaperConjecture ↔ ∀ j : ℕ,2≤j → ∀ A : ℤ[X],factorBank j A → ¬passes j A := by
  rw [paper_iff_no_exceptions]
  constructor
  · intro no j ge A bank pass
    have m : exponentOf A j∈exceptions j := (exact_decoding (by omega : 0<j)) ▸ ⟨A,⟨bank,pass⟩,rfl⟩
    rw [no j ge] at m
    exact m
  · intro no j ge
    rw [exact_decoding (by omega : 0<j)]
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro _ ⟨A,⟨bank,pass⟩,_⟩
    exact no j ge A bank pass

#print axioms jones_conjecture_iff_unit_tests
end
end CunninghamChain.JonesUnitEquations
