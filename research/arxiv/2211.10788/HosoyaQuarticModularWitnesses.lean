import HosoyaQuarticRootTests

/-! Five regular primes realizing successive changes of sign on the quartic roots. -/
namespace Arxiv.«2211.10788».QuarticTests
open Polynomial Finset Erdos478 Erdos478.FrobeniusCounts
noncomputable section

def witnessPrime : Fin 5 → ℕ := ![563,677,541,2281,661]
instance witness_prime (j : Fin 5) : Fact (witnessPrime j).Prime := by
  fin_cases j <;> constructor <;> decide +kernel

def coordinate : Fin 5 → Test := ![.imaginary,.five,.eleven,.sourceQuartic,.targetQuartic]

private def value {R : Type*} [CommRing R] (x : R) : Test → R
  | .sourceCubic => x^3-3*x+3
  | .targetCubic => x^3-363*x-3267
  | .imaginary => x^2+1
  | .five => x^2-5
  | .eleven => x^2-11
  | .sourceQuartic => x^4-4*x^2+5
  | .targetQuartic => x^4-484*x^2-6655

private theorem eval_form {R : Type*} [CommRing R] (x : R) (i : Test) :
    (form R i).eval x = value x i := by
  cases i <;> simp [form,quadratic,biquadratic,value,CubicFields.sourceCubic,CubicFields.scaledTarget,
    Polynomial.eval_ofNat] <;> ring

private def rawCount (p : ℕ) [NeZero p] (i : Test) :=
  (univ.filter (fun x : ZMod p => value x i=0)).card

private theorem count_correct (p : ℕ) [NeZero p] (i : Test) :
    primeRoots (form ℤ i) p = rawCount p i := by
  let t := univ.filter (fun x : ZMod p => value x i=0)
  let e : RootPairs.solutions (form ℤ i) (ZMod p) ≃ t :=
    Equiv.subtypeEquivRight fun x => by simp [t,←eval_map,form_map,eval_form]
  exact (Nat.card_congr e).trans (Nat.card_eq_finsetCard t)

def counts (j : Fin 5) : Test → ℕ
  | .sourceCubic | .targetCubic => 3
  | .imaginary => ![0,2,2,2,2] j
  | .five => ![0,0,2,2,2] j
  | .eleven => ![2,0,0,2,2] j
  | .sourceQuartic => ![0,2,0,0,4] j
  | .targetQuartic => ![0,0,0,4,0] j

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
/-- Exhaustive counts of the actual polynomial roots, with the kernel reducing
the five finite fields. -/
theorem sample_counts (j : Fin 5) (i : Test) :
    primeRoots (form ℤ i) (witnessPrime j) = counts j i := by
  rw [count_correct]
  fin_cases j <;> cases i <;> decide +kernel

private theorem sample_regular (j : Fin 5) (i : Test) :
    regular (ZMod (witnessPrime j)) i := by
  fin_cases j <;> cases i <;> dsimp [regular,witnessPrime] <;> decide +kernel

theorem rational_regular (i : Test) : regular ℚ i := by
  cases i <;> norm_num [regular]

/-- A single automorphism at each of the five primes fixes all the cubic roots,
fixes all roots at earlier coordinates and has no fixed root at its coordinate. -/
theorem triangular_witness (j : Fin 5) :
    ∃ h : Aut FieldOfTests,
      fixed FieldOfTests (form ℤ .sourceCubic) h=3 ∧
      fixed FieldOfTests (form ℤ .targetCubic) h=3 ∧
      (∀ k : Fin 5, k < j → fixed FieldOfTests (form ℤ (coordinate k)) h=size (coordinate k)) ∧
      fixed FieldOfTests (form ℤ (coordinate j)) h=0 := by
  let : NumberField FieldOfTests := ⟨⟩
  let : IsGalois ℚ FieldOfTests :=
    { to_isSeparable := inferInstance, to_normal := SplittingField.instNormal _ }
  obtain ⟨h,hh⟩ := LocalWitness.simultaneous_witness FieldOfTests (witnessPrime j)
  have eq (i : Test) : fixed FieldOfTests (form ℤ i) h=counts j i := by
    apply Eq.trans _ (sample_counts j i)
    apply hh _ (form_monic ℤ i)
    · rw [form_map]
      have sep : ((form ℚ i).map (algebraMap ℚ FieldOfTests)).Separable :=
        (form_separable ℚ i (rational_regular i)).map
      rwa [form_map] at sep
    · rw [form_map]; exact form_splits i
    · rw [form_map]; exact form_separable _ i (sample_regular j i)
  refine ⟨h,eq .sourceCubic,eq .targetCubic,?_,?_⟩
  · intro k hk
    rw [eq]
    exact (by decide +kernel : ∀ a b : Fin 5, b < a → counts a (coordinate b)=size (coordinate b)) j k hk
  · rw [eq]
    fin_cases j <;> rfl

#print axioms sample_counts
#print axioms triangular_witness
end
end Arxiv.«2211.10788».QuarticTests
