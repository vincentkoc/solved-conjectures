import HosoyaBinarySignedTail
import HosoyaBinaryTailExtension

/-! Binary Hadamard factors on a positive-step upper Hosoya progression. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open HosoyaRadicalClasses
noncomputable section

private theorem signed_from_tail {f g : ℕ → ℤ} (hg : Binary g) {r d : ℕ}
    (hd : 0<d) (prod : ∀ n : ℕ, f n*g n=(lucasFibonacciSum (r+d*n):ℤ))
    (tail : SignedGeometric (fun n => f (n+2))) : SignedGeometric f := by
  obtain ⟨ε,he,run⟩ := tail
  let σ : Golden := ε
  let z : Golden := f 2
  let G (n : ℕ) := z*(g n:Golden)
  have sqσ : σ^2=1 := by rcases he with h|h <;> simp [σ,h]
  have unit (n : ℕ) : σ^n*σ^n=1 := by rw [←mul_pow,←sq,sqσ,one_pow]
  have σ0 : σ≠0 := fun h => by simp [h] at sqσ
  have cast_prod (n : ℕ) : (f n:Golden)*(g n:Golden)=(lucasFibonacciSum (r+d*n):Golden) := by exact_mod_cast prod n
  have twist (n : ℕ) : σ^n*(lucasFibonacciSum (r+d*n):Golden)=
      plusAmp r*(σ*phi^d)^n+minusAmp r*(σ*conjugate^d)^n := by
    rw [binet_progression,mul_pow,mul_pow]; ring
  have high (n : ℕ) : (f (n+2):Golden)=z*σ^(n+2) := by
    rw [pow_add,sqσ,mul_one]
    dsimp [z,σ]
    have h : f (n+2)=f 2*ε^n := run n
    exact_mod_cast h
  have matchTail (n : ℕ) : G (n+2)=plusAmp r*(σ*phi^d)^(n+2)+minusAmp r*(σ*conjugate^d)^(n+2) := by
    rw [←twist,←cast_prod,high]
    dsimp [G]
    linear_combination -z*(g (n+2):Golden)*unit (n+2)
  obtain ⟨t,s,h⟩ := hg
  have recurrence (n : ℕ) : G (n+2)=(t:Golden)*G (n+1)+(s:Golden)*G n := by
    have castRec : (g (n+2):Golden)=(t:Golden)*(g (n+1):Golden)+(s:Golden)*(g n:Golden) := by
      simpa using congrArg (algebraMap ℚ Golden) (h n)
    dsimp [G]
    linear_combination z*castRec
  obtain ⟨u0,uv,A0⟩ := distinct_progression r d hd
  obtain ⟨v0,B0⟩ := other_progression_nonzero r d
  have allTerms := continue_two_root_tail (fun e => uv (mul_left_cancel₀ σ0 e))
    (mul_ne_zero σ0 u0) (mul_ne_zero σ0 v0) A0 B0 recurrence matchTail
  have formula (n : ℕ) : f n=f 2*ε^n := by
    have value_ne : lucasFibonacciSum (r+d*n)≠0 := by
      have hp := Nat.fib_pos.mpr (by omega : 0<r+d*n+2)
      unfold lucasFibonacciSum
      omega
    have gn : (g n:Golden)≠0 := fun hn => (show (lucasFibonacciSum (r+d*n):Golden)≠0 by exact_mod_cast value_ne)
      (by rw [←cast_prod,hn,mul_zero])
    have eq := (allTerms n).trans (twist n).symm
    rw [←cast_prod] at eq
    have scale : z=σ^n*(f n:Golden) := mul_right_cancel₀ gn (by simpa only [G,mul_assoc] using eq)
    have undo : (f n:Golden)=z*σ^n := by rw [scale]; linear_combination -(f n:Golden)*unit n
    dsimp [z,σ] at undo
    exact_mod_cast undo
  refine ⟨ε,he,fun n => ?_⟩
  rw [formula n,show f 0=f 2 by simpa using formula 0]

/-- If two integer sequences satisfying rational binary recurrences have the
upper diagonal as their termwise product on an affine progression, one factor
is constant or alternates only in sign, starting at index zero. -/
theorem binary_factor_classification {f g : ℕ → ℤ} (hf : Binary f) (hg : Binary g) {r d : ℕ}
    (hd : 0<d) (prod : ∀ n : ℕ, f n*g n=(lucasFibonacciSum (r+d*n):ℤ)) :
    SignedGeometric f ∨ SignedGeometric g := by
  rcases binary_signed_tail hf hg hd prod with left|right
  · exact Or.inl (signed_from_tail hg hd prod left)
  · exact Or.inr (signed_from_tail hf hd (fun n => (mul_comm _ _).trans (prod n)) right)

#print axioms binary_factor_classification
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
