import HosoyaArbitraryFactorClasses
import HosoyaSplitFactorCriterion
import Mathlib.Algebra.Polynomial.Expand

/-! A single rational recurrence for both interlaced integer factors. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section

def residuePolynomial (d T N : ℕ) : ℚ[X] := X^(T*N)*expand ℚ T (parityPolynomial (d*T))

private theorem stride_apply (p : ℚ[X]) (T : ℕ) (f : ℕ→ℚ) (n : ℕ) :
    aeval sequenceShift (expand ℚ T p) f n =
      aeval sequenceShift p (fun i => f (n+T*i)) 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,Pi.add_apply,hp,hq]
  | monomial i c =>
    simp only [expand_monomial,aeval_monomial,Module.End.mul_apply,Module.algebraMap_end_apply,
      Pi.smul_apply,smul_eq_mul,shift_power,Nat.zero_add,Nat.mul_comm i T]

private theorem constant_along_stride {h : ℕ→ℤ} {T N n : ℕ} (tp : 0<T) (large : T*N≤n)
    (fixed : ∀ i : ℕ, h (T*(N+i)+(n%T))=h (T*N+(n%T))) :
    ∀ i : ℕ, h (n+T*i)=h n := by
  have q : N≤n/T := (Nat.le_div_iff_mul_le tp).mpr (Nat.mul_comm T N ▸ large)
  have base := Nat.mod_add_div n T
  have eq (i : ℕ) : T*(N+(n/T-N+i))+n%T=n+T*i := by
    rw [show N+(n/T-N+i)=n/T+i by omega,Nat.mul_add]
    omega
  have hit (i : ℕ) := eq i ▸ fixed (n/T-N+i)
  intro i
  exact (hit i).trans (by simpa using (hit 0).symm)

theorem common_recurrence_of_classes {f g : ℕ→ℤ} {r d : ℕ}
    (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ))
    (classes : ResidueConstantFactors f g) :
    ∃ T N : ℕ, 0<T ∧ ∃ E : LinearRecurrence ℚ, E.charPoly=residuePolynomial d T N ∧
      E.IsSolution (fun n => (f n:ℚ)) ∧ E.IsSolution (fun n => (g n:ℚ)) := by
  obtain ⟨T,N,tp,cls⟩ := classes
  let E := recurrenceOfMonic (residuePolynomial d T N)
  have char : E.charPoly=residuePolynomial d T N := recurrence_char
    ((monic_X_pow (T*N)).mul ((parity_polynomial_monic (d*T)).expand tp))
  have tail (n : ℕ) (large : T*N≤n) :
      residual (d*T) (fun i => (f (n+T*i):ℚ)) 0=0 ∧
      residual (d*T) (fun i => (g (n+T*i):ℚ)) 0=0 := by
    have grid (i : ℕ) : f (n+T*i)*g (n+T*i)=(lucasFibonacciSum ((r+d*n)+(d*T)*i):ℤ) := by
      rw [prod,show r+d*(n+T*i)=(r+d*n)+(d*T)*i by ring]
    rcases cls ⟨n%T,Nat.mod_lt n tp⟩ with left|right
    · have fix := constant_along_stride tp large left
      exact constant_transfers grid (n:=0) (by simpa using fix 2) (by simpa using fix 4) (by simpa using fix 6)
    · have fix := constant_along_stride tp large right
      exact (constant_transfers (fun i => (mul_comm ..).trans (grid i)) (n:=0)
        (by simpa using fix 2) (by simpa using fix 4) (by simpa using fix 6)).symm
  have solution (h : ℕ→ℤ) (eq : ∀ n, T*N≤n → residual (d*T) (fun i => (h (n+T*i):ℚ)) 0=0) :
      E.IsSolution (fun i => (h i:ℚ)) := by
    apply (annihilated_iff_solution _ _).mp
    funext n
    rw [char,residuePolynomial,map_mul,map_pow,aeval_X,Module.End.mul_apply,shift_power,stride_apply,
      parity_polynomial_apply]
    exact eq _ (by omega)
  exact ⟨T,N,tp,E,char,solution f (fun n hn => (tail n hn).1),solution g (fun n hn => (tail n hn).2)⟩

theorem rational_factors_iff_residue_constants {f g : ℕ→ℤ} {r d : ℕ} (hd : 0<d)
    (prod : ∀ n, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    ((∃ E : LinearRecurrence ℚ, E.IsSolution (fun n => (f n:ℚ))) ∧
      (∃ R : LinearRecurrence ℚ, R.IsSolution (fun n => (g n:ℚ)))) ↔ ResidueConstantFactors f g := by
  constructor
  · rintro ⟨⟨E,he⟩,⟨R,hr⟩⟩
    exact arbitrary_recurrence_factor_classes E R he hr hd prod
  · intro cls
    obtain ⟨_,_,_,E,_,hf,hg⟩ := common_recurrence_of_classes prod cls
    exact ⟨⟨E,hf⟩,⟨E,hg⟩⟩

#print axioms common_recurrence_of_classes
#print axioms rational_factors_iff_residue_constants
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
