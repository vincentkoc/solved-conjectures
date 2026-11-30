import Green27MinimalGraphRigidity
import Mathlib.Combinatorics.Additive.FreimanHom
import FormalConjectures.GreensOpenProblems.«27»

/-! Affine rigidity of minimizers for Green’s no-unique-sum problem. -/

open Filter

namespace Green27ExtremalFreimanMaps

open Finset Green27MinimalGraphRigidity

variable {p : ℕ} [Fact p.Prime]

/-- Any admissible set bounds the exact infimum in the pinned problem. -/
theorem le_card {A : Finset (ZMod p)} (size : 2 ≤ A.card)
    (nus : HasNoUniqueRepresentation A) : Green27.m p ≤ A.card := by
  unfold Green27.m
  apply csInf_le
  · refine ⟨0,?_⟩
    rintro _ ⟨T,_,_,rfl⟩
    positivity
  · exact ⟨A,size,nus,rfl⟩

theorem minimizing {A : Finset (ZMod p)} (size : 2 ≤ A.card)
    (nus : HasNoUniqueRepresentation A) (attains : (A.card : ℝ) = Green27.m p) :
    Minimum A := by
  refine ⟨size,nus,?_⟩
  intro T hT lt h
  have q := le_card hT h
  rw [← attains] at q
  exact lt.not_ge (by exact_mod_cast q)

/-- A Freiman map into the prime field on a smallest admissible set is affine
unless the exact Green 27 minimum already has at least quadratic logarithmic size. -/
theorem canonical {A : Finset (ZMod p)} (size : 2 ≤ A.card)
    (nus : HasNoUniqueRepresentation A) (attains : (A.card : ℝ) = Green27.m p)
    (f : ZMod p → ZMod p) (map : IsAddFreimanHom 2 (A : Set (ZMod p)) Set.univ f) :
    (∃ s b : ZMod p, ∀ x ∈ A, f x = s*x+b) ∨
      (Real.log (p : ℝ))^2 ≤ 2*(Real.log 25)^2*Green27.m p := by
  classical
  by_cases aff : ∃ s b : ZMod p, ∀ x ∈ A, f x = s*x+b
  · exact Or.inl aff
  right
  have nonaff : ∀ s b, ∃ x ∈ A, f x-s*x ≠ b := by
    intro s b
    by_contra! all
    exact aff ⟨s,b,fun x hx => by linear_combination all x hx⟩
  let n := Nat.log 25 (p-1)
  have pp := (Fact.out : p.Prime).two_le
  have q₀ : 25^n < p := lt_of_le_of_lt
    (Nat.pow_log_le_self 25 (by omega : p-1 ≠ 0)) (by omega)
  have q₁ : p ≤ 25^(n+1) := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 25) (p-1)
    change p ≤ 25^((Nat.log 25 (p-1))+1)
    omega
  have tri := triangular (minimizing size nus attains) f (isAddFreimanHom_two.mp map).2 nonaff q₀
  have q₂ : (p : ℝ) ≤ 25^(n+1) := by exact_mod_cast q₁
  have lp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have logs := Real.log_le_log lp q₂
  rw [Real.log_pow] at logs
  push_cast at logs
  have lnon : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  have sq := pow_le_pow_left₀ lnon logs 2
  have t : ((n:ℝ)+1)*((n:ℝ)+2) ≤ 2*(A.card:ℝ) := by exact_mod_cast tri
  have : ((n:ℝ)+1)^2 ≤ 2*(A.card:ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have scale := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.log 25))
  rw [← attains]
  nlinarith [sq,scale]

/-- A positive answer to the pinned upper-improvement question forces eventual
affine rigidity of every Freiman map on every cardinality minimizer. -/
theorem upper_forces_rigidity {answer : ℕ → ℝ}
    (improve : Asymptotics.IsLittleO Green27.primesAtTop answer Green27.upperBest)
    (bound : Asymptotics.IsBigO Green27.primesAtTop Green27.m answer) :
    ∀ᶠ p in Green27.primesAtTop, ∀ (A : Finset (ZMod p)),
      2 ≤ A.card → HasNoUniqueRepresentation A → (A.card : ℝ) = Green27.m p →
      ∀ f : ZMod p → ZMod p, IsAddFreimanHom 2 (A : Set (ZMod p)) Set.univ f →
        ∃ s b : ZMod p, ∀ x ∈ A, f x=s*x+b := by
  have small := bound.trans_isLittleO improve
  have pos : 0 < Real.log 25 := Real.log_pos (by norm_num)
  have scale : 0 < 2*(Real.log 25)^2 := by positivity
  have eps : 0 < (2*(Real.log 25)^2)⁻¹/2 := by positivity
  have hp : ∀ᶠ p in Green27.primesAtTop, Nat.Prime p :=
    Filter.Eventually.filter_mono inf_le_right (Filter.eventually_principal.mpr fun _ h => h)
  filter_upwards [small.bound eps,hp] with p lim prime
  intro A size nus att f hf
  let _ : Fact p.Prime := ⟨prime⟩
  apply (canonical size nus att f hf).resolve_right
  have logp : 0 < Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast prime.one_lt)
  simp only [Green27.upperBest,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log (p:ℝ)))] at lim
  have q := mul_le_mul_of_nonneg_left ((le_abs_self _).trans lim) scale.le
  have cancel : (2*(Real.log 25)^2)*(((2*(Real.log 25)^2)⁻¹/2)*(Real.log (p:ℝ))^2)
      = (Real.log (p:ℝ))^2/2 := by field_simp
  rw [cancel] at q
  nlinarith [sq_pos_of_pos logp]

end Green27ExtremalFreimanMaps

#print axioms Green27ExtremalFreimanMaps.le_card
#print axioms Green27ExtremalFreimanMaps.minimizing
#print axioms Green27ExtremalFreimanMaps.canonical
#print axioms Green27ExtremalFreimanMaps.upper_forces_rigidity
