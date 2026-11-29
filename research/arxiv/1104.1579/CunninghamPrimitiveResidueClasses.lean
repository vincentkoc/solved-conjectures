import CunninghamResidualProgression

/-! A finite set of reduced classes describes every seed with no excess
small-prime valuations after dividing by the paired fixed divisor. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset
open scoped Classical
noncomputable section

def smallModulus (k H : ℕ) := ∏ q∈H.primesLE, q^(exponent k q+1)

theorem smallModulus_pos (k H : ℕ) : 0<smallModulus k H :=
  prod_pos (fun _ h => pow_pos (Nat.prime_of_mem_primesLE h).pos _)

local instance mod_ne (k H : ℕ) : NeZero (smallModulus k H) := ⟨(smallModulus_pos k H).ne'⟩

theorem smallModulus_away (k H : ℕ) {p : ℕ} (pr : p.Prime) (big : H<p) :
    (smallModulus k H).Coprime p := by
  apply Nat.Coprime.symm
  apply Nat.coprime_prod_right_iff.mpr
  intro q h
  obtain ⟨early,prime⟩ := Nat.mem_primesLE.mp h
  exact ((Nat.coprime_primes pr prime).mpr (by omega)).pow_right _

def primitiveClasses (k H : ℕ) : Finset (ZMod (smallModulus k H)) :=
  univ.filter fun a => IsUnit a ∧ ∀ q∈H.primesLE,
    (prefixProduct k (a.val+smallModulus k H)).factorization q=exponent k q

theorem unit_of_primitive {k H : ℕ} {a : ZMod (smallModulus k H)} (ha : a∈primitiveClasses k H) : IsUnit a :=
  (mem_filter.mp ha).2.1

theorem clean_valuation {k p q : ℕ} (pos : 0<p) (qp : q.Prime) :
    ¬q∣residual k p ↔ (prefixProduct k p).factorization q=exponent k q := by
  have low := (Nat.factorization_le_iff_dvd (fixed_positive k).ne' (prefix_pos k pos).ne').mpr (fixed_dvd k pos) q
  rw [fixed_valuation k qp] at low
  constructor
  · intro no
    have zero := Nat.factorization_eq_zero_of_not_dvd no
    rw [residual,Nat.factorization_div (fixed_dvd k pos),Finsupp.tsub_apply,fixed_valuation k qp] at zero
    omega
  · intro eq div
    have above := qp.factorization_pos_of_dvd (residual_pos k pos).ne' div
    rw [residual,Nat.factorization_div (fixed_dvd k pos),Finsupp.tsub_apply,fixed_valuation k qp,eq,
      Nat.sub_self] at above
    omega

theorem mem_primitive_classes (k H : ℕ) {p : ℕ} (pr : p.Prime) (big : H<p) :
    (p:ZMod (smallModulus k H))∈primitiveClasses k H ↔ ∀ q∈H.primesLE, ¬q∣residual k p := by
  let W := smallModulus k H
  let a : ZMod W := p
  have wp : 0<W := smallModulus_pos k H
  have pos : 0<a.val+W := by omega
  have cp : IsUnit a := (ZMod.isUnit_iff_coprime ..).mpr (smallModulus_away k H pr big).symm
  have cls : p ≡ a.val+W [MOD W] := (ZMod.natCast_eq_natCast_iff ..).mp (by simp [a])
  have at_q (q) (h : q∈H.primesLE) := cls.of_dvd (dvd_prod_of_mem (fun q => q^(exponent k q+1)) h :
    q^(exponent k q+1) ∣ W)
  constructor
  · intro mem q h
    have val := (mem_filter.mp mem).2.2 q h
    exact (clean_valuation pr.pos (Nat.prime_of_mem_primesLE h)).mpr
      (valuation_congr (Nat.prime_of_mem_primesLE h) pr.pos pos (at_q q h) k val)
  · intro clean
    refine mem_filter.mpr ⟨mem_univ _,cp,?_⟩
    intro q h
    have qp := Nat.prime_of_mem_primesLE h
    exact valuation_congr qp pos pr.pos (at_q q h).symm k ((clean_valuation pr.pos qp).mp (clean q h))

theorem primitiveClasses_nonempty (k H : ℕ) : (primitiveClasses k H).Nonempty := by
  obtain ⟨p,⟨pr,vals⟩,big⟩ :=
    (prime_seed_minima k H.primesLE (fun q h => Nat.prime_of_mem_primesLE h)).exists_gt H
  exact ⟨p,(mem_primitive_classes k H pr big).mpr (fun q h =>
    (clean_valuation pr.pos (Nat.prime_of_mem_primesLE h)).mpr (vals q h))⟩

#print axioms mem_primitive_classes
#print axioms primitiveClasses_nonempty
end
end CunninghamChain.PairedFixedDivisor
