import CunninghamPrimeDirichletMass

/-! # The bounded regular part of prime logarithmic mass in a reduced progression

The continuous auxiliary function from Mathlib's Dirichlet theorem controls the
full von Mangoldt sum. Nonprime prime powers contribute a bounded error.
-/

open Finset Filter Topology ArithmeticFunction
open ArithmeticFunction.vonMangoldt CunninghamChain.PrimeMass
namespace FeitThompsonPrimeConjecture.PrimeRows

theorem bounded_prime_pole {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) :
    ∃ C : ℝ, 0≤C ∧ ∀ s : ℝ, 1<s → s≤2 →
      |mass {n | (n:ZMod m)=a} s-(m.totient:ℝ)⁻¹/(s-1)| ≤ C := by
  classical
  let A := {n : ℕ | (n:ZMod m)=a}
  let F (s : ℝ) := ∑' n, residueClass a n/(n:ℝ)^s
  let E (s : ℝ) := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n)/(n:ℝ)^s
  have hn (n : ℕ) : 0≤(if n.Prime then 0 else residueClass a n) := by
    split_ifs <;> first | rfl | exact residueClass_nonneg ..
  have small {s : ℝ} (hs : 1<s) (n : ℕ) :
      (if n.Prime then 0 else residueClass a n)/(n:ℝ)^s ≤ (if n.Prime then 0 else residueClass a n)/n := by
    rcases n.eq_zero_or_pos with rfl|hp
    · simp
    · apply div_le_div_of_nonneg_left (hn n) (by exact_mod_cast hp)
      conv_lhs => rw [←Real.rpow_one (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) hs.le
  have esum {s : ℝ} (hs : 1<s) := Summable.of_nonneg_of_le
    (fun n => div_nonneg (hn n) (show 0 ≤ (n:ℝ)^s by positivity)) (small hs)
    (summable_residueClass_non_primes_div a)
  have decomp {s : ℝ} (hs : 1<s) : F s = mass A s+E s := by
    dsimp only [mass,E,F]
    rw [←(summable_weight A hs).tsum_add (esum hs)]
    apply tsum_congr
    intro n
    by_cases hp : n.Prime
    · simp [weight,A,hp,residueClass,Set.indicator_apply,vonMangoldt_apply_prime hp]
    · simp [weight,hp]
  let aux (x : ℝ) := (LFunctionResidueClassAux a x).re
  have hid {s : ℝ} (hs : 1<s) : F s=aux s+(m.totient:ℝ)⁻¹/(s-1) := by
    unfold F aux
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_tsum,Complex.ofReal_div,Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast,Complex.ofReal_add,Complex.ofReal_inv,Complex.ofReal_sub,Complex.ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hs,
      eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (Complex.ofReal_re s ▸ hs)),sub_add_cancel,LSeries,LSeries.term]
    refine tsum_congr fun n => ?_
    split_ifs with h
    · simp [h]
    · rfl
  have haux : ContinuousOn aux (Set.Ici 1) :=
    Complex.continuous_re.continuousOn.comp (t:=Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp Complex.continuous_ofReal.continuousOn fun x hx => by
        simpa only [Set.mem_ofPred_eq,Complex.ofReal_re,Set.mem_Ici] using hx
  obtain ⟨x,hx,top⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (1:ℝ)≤2))
    ((haux.abs).mono (fun _ h => h.1))
  let B := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n)/n
  have bnn : 0≤B := tsum_nonneg fun n => div_nonneg (hn n) (Nat.cast_nonneg _)
  refine ⟨|aux x|+B,add_nonneg (abs_nonneg _) bnn,?_⟩
  intro s hs hs'
  have e0 : 0≤E s := tsum_nonneg fun n => div_nonneg (hn n) (by positivity)
  have e1 : E s ≤ B := (esum hs).tsum_le_tsum (small hs) (summable_residueClass_non_primes_div a)
  have eq : mass A s-(m.totient:ℝ)⁻¹/(s-1) = aux s-E s := by
    linarith only [hid hs,decomp hs]
  change |mass A s-_|≤_
  rw [eq]
  have bd : |aux s|≤|aux x| := top ⟨hs.le,hs'⟩
  have tri := abs_sub (aux s) (E s)
  rw [abs_of_nonneg e0] at tri
  linarith

end FeitThompsonPrimeConjecture.PrimeRows

#print axioms FeitThompsonPrimeConjecture.PrimeRows.bounded_prime_pole
