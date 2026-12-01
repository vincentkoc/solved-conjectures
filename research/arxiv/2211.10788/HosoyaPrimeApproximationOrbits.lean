import HosoyaPrimeApproximationForm
import LucasFibonacciDiagonalUnion
import LucasFibonacciPellCriterion

/-! The oriented quadratic form represents exactly the two published neighbor diagonals. -/
namespace Arxiv.«2211.10788».PrimeApproximation
def diagonal (lower : Bool) (p : ℕ) : Prop :=
  if lower then IsLowerNeighborValue p else ∃ n,p=lucasFibonacciSum n

theorem natural_norm {p x : ℕ} :
    (x^2=5*p^2+44 ∨ x^2+44=5*p^2) ↔ |(x:ℤ)^2-5*(p:ℤ)^2|=44 := by
  constructor
  · rintro (h|h) <;> zify at h <;> rcases abs_cases ((x:ℤ)^2-5*(p:ℤ)^2) with h'|h' <;> omega
  · intro eq
    rcases abs_cases ((x:ℤ)^2-5*(p:ℤ)^2) with h|h
    · left;zify;omega
    · right;zify;omega

theorem diagonal_iff_oriented (lower : Bool) (p : ℕ) : diagonal lower p ↔
    ∃ a : ℤ,0≤coordinate lower p a ∧ |form p a|=1 := by
  have transfer (a : ℤ) {x : ℕ} (eq : (x:ℤ)=coordinate lower p a) :
      (x^2=5*p^2+44 ∨ x^2+44=5*p^2) ↔ |form p a|=1 := by
    rw [natural_norm,eq,coordinate_square,abs_mul]
    norm_num
  cases lower
  · change (∃ n,p=lucasFibonacciSum n) ↔ _
    rw [exists_lucasFibonacciSum_iff_pell]
    constructor
    · rintro ⟨x,cl,sq⟩
      change x%22=(7*p)%22 at cl
      have c : (x:ℤ)%22=(7*(p:ℤ))%22 := by exact_mod_cast cl
      let a:=(7*(p:ℤ))/22-(x:ℤ)/22
      have e : (x:ℤ)=coordinate false p a := by simp [coordinate,orient,a];omega
      exact ⟨a,e ▸ Int.natCast_nonneg x,(transfer a e).mp sq⟩
    · rintro ⟨a,pos,f⟩
      let x:=(coordinate false p a).toNat
      have e : (x:ℤ)=coordinate false p a := Int.toNat_of_nonneg pos
      refine ⟨x,?_,(transfer a e).mpr f⟩
      change x%22=(7*p)%22
      have c : (x:ℤ)%22=(7*(p:ℤ))%22 := by simp [coordinate,orient] at e;omega
      exact_mod_cast c
  · change IsLowerNeighborValue p ↔ _
    rw [lower_diagonal_iff_pell]
    constructor
    · rintro ⟨x,⟨k,hk⟩,sq⟩
      have e : (x:ℤ)=coordinate true p k := by zify at hk;simp [coordinate,orient];omega
      exact ⟨k,e ▸ Int.natCast_nonneg x,(transfer k e).mp sq⟩
    · rintro ⟨a,pos,f⟩
      let x:=(coordinate true p a).toNat
      have e : (x:ℤ)=coordinate true p a := Int.toNat_of_nonneg pos
      refine ⟨x,?_,(transfer a e).mpr f⟩
      have eq : (x:ℤ)+7*p=22*a := by simp [coordinate,orient] at e;omega
      exact_mod_cast (show (22:ℤ)∣(x:ℤ)+7*p from ⟨a,eq⟩)

#print axioms diagonal_iff_oriented
end Arxiv.«2211.10788».PrimeApproximation
