import CunninghamJonesParameterInequality
import CunninghamJonesExponentialCutoff

/-! Jones (2011), Conjecture 4.1, reduced to a bounded irreducibility search in each degree. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Finset
open scoped Polynomial

def cutoffConstant (j N : ℕ) := 4*2^j*(ratioScale j*(2*j))^(2*N)
def parameterCutoff (j N : ℕ) := (2*j)*(2+growthCutoff (2*N) (cutoffConstant j N))

theorem irreducible_at_cutoff {j t N : ℕ} {σ : Tower j →+* ℂ}
    (input : ArchimedeanInput σ N) (hj : 0<j) (odd : Odd t) (large : parameterCutoff j N≤t) :
    Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) := by
  by_contra red
  let b:=t/(2*j)
  have jp : 0<2*j := by omega
  have hb : 2+growthCutoff (2*N) (cutoffConstant j N)≤b :=
    (Nat.le_div_iff_mul_le jp).mpr (by simpa [parameterCutoff,Nat.mul_comm] using large)
  have b2 : 2≤b := by omega
  have prod : 2*j*b≤t := Nat.mul_div_le _ _
  have tge : b*j+j+1≤t := by
    have h:=Nat.mul_le_mul_right j b2
    nlinarith only [prod,h,hj]
  have sub:=parameter_inequality input hj odd b2 tge red
  have rem:=Nat.mod_lt t jp
  have decomp:=Nat.div_add_mod t (2*j)
  change 2*j*b+t%(2*j)=t at decomp
  have ts : t+1≤2*j*(b+1) := by rw [Nat.mul_succ];omega
  have high : 2^b≤cutoffConstant j N*(b+1)^(2*N) := calc
    _ ≤ _ := sub
    _ ≤ 4*2^j*(ratioScale j*(2*j*(b+1)))^(2*N) := by gcongr
    _ = _ := by rw [←Nat.mul_assoc (ratioScale j),mul_pow,cutoffConstant];ring
  exact (not_lt_of_ge high) (exp_dominates (by omega : growthCutoff (2*N) (cutoffConstant j N)≤b))

theorem jones_conjecture_iff_bounded_tests (N : ℕ→ℕ)
    (input : ∀ j,2≤j → ∃ σ : Tower j →+* ℂ,ArchimedeanInput σ (N j)) :
    PaperConjecture ↔ ∀ j : ℕ,2≤j → ∀ t∈range (parameterCutoff j (N j)),
      Odd t → 3≤t → j≠t →
      Irreducible ((jonesSumPolynomial (jonesConstant t) j).map (Int.castRingHom ℚ)) := by
  rw [paper_iff_no_exceptions]
  constructor
  · intro empty j hj t _ odd lo ne
    by_contra red
    have h : t∈exceptions j := ⟨odd,lo,ne,red⟩
    rw [empty j hj] at h
    exact h
  · intro tests j hj
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨odd,lo,ne,red⟩
    by_cases h : t<parameterCutoff j (N j)
    · exact red (tests j hj t (mem_range.mpr h) odd lo ne)
    · obtain ⟨σ,s⟩:=input j hj
      exact red (irreducible_at_cutoff s (by omega) odd (by omega))

#print axioms irreducible_at_cutoff
#print axioms jones_conjecture_iff_bounded_tests
end CunninghamChain.JonesUnitEquations
