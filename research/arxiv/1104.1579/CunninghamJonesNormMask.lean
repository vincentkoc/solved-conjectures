import CunninghamJonesNormScales
import CunninghamJonesGrowingPrimeBases

/-! Comparison with smaller parameter windows after omitting candidate norm roots. -/
namespace CunninghamChain.JonesParameterScales
open Finset JonesOrderGrid JonesParameterGap Polynomial
open scoped Classical
noncomputable section

def candidates (U T : ℕ) := (Ioc U T).filter candidate

def badOutside (T X : ℕ) (excluded : Finset ℕ) := X.primesLE.filter fun q =>
  ∃ t ∈ parameters T, t ∉ excluded ∧ ∃ n : ℕ,
  ¬Irreducible ((jonesSumPolynomial (jonesConstant t) (q^n)).map (Int.castRingHom ℚ))

theorem at_most_one (U T : ℕ) (small : T+3 ≤ 2^(U/2)) : (candidates U T).card ≤ 1 := by
  apply card_le_one.mpr
  intro t ht u hu
  have both {a : ℕ} (h : a ∈ candidates U T) : U<a ∧ a≤T ∧ candidate a := by
    simpa [candidates,and_assoc] using h
  have excl {a b : ℕ} (ha : a ∈ candidates U T) (hb : b ∈ candidates U T) (lt : a<b) : False := by
    have gap := candidate_gap (both ha).2.2 (both hb).2.2 lt
    have le := Nat.pow_le_pow_right (by decide : 0<2) (show U/2 ≤ (a+1)/2 by have := (both ha).1;omega)
    have := (both hb).2.1
    omega
  rcases lt_trichotomy t u with h|h|h
  · exact (excl ht hu h).elim
  · exact h
  · exact (excl hu ht h).elim

theorem tile_candidates {k T : ℕ} (hk : 6 ≤ k) (bound : T ≤ scale (k+5)) :
    (candidates (scale k) T).card ≤ 1 := by
  apply at_most_one
  have a := scale_mono (show k+5 ≤ 2*k+5 by omega)
  have b := scale_gap_bound hk
  omega

theorem outside_empty (T X : ℕ) : badOutside T X ∅ = badBases T X := by
  simp [badOutside,badBases]

def totientPrimes (T : ℕ) :=
  (parameters T).biUnion fun t => (jonesConstant t).totient.primeFactors

theorem comparison (U T X : ℕ) :
    badOutside T X (candidates U T) ⊆ badBases U X ∪ totientPrimes T := by
  intro q h
  obtain ⟨qx,t,pt,out,n,red⟩ := mem_filter.mp h
  obtain ⟨rt,lo,odd⟩ := mem_filter.mp pt
  by_cases early : t≤U
  · exact mem_union_left _ (mem_filter.mpr ⟨qx,t,mem_filter.mpr ⟨mem_range.mpr (by omega),lo,odd⟩,n,red⟩)
  apply mem_union_right
  apply mem_biUnion.mpr
  refine ⟨t,pt,?_⟩
  have pr := Nat.prime_of_mem_primesLE qx
  have six := (parameter_size lo odd).1
  by_contra no
  have nd : ¬q∣(jonesConstant t).totient := fun d => no (Nat.mem_primeFactors.mpr
    ⟨pr,d,(Nat.totient_pos.mpr (by omega : 0<jonesConstant t)).ne'⟩)
  have ex : exceptional t := ⟨lo,odd,q^n,pow_pos pr.pos _,(pr.coprime_iff_not_dvd.mpr nd).pow_left _,red⟩
  have hi := mem_range.mp rt
  exact out (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,candidate_of_exceptional ex⟩)

#print axioms at_most_one
#print axioms tile_candidates
#print axioms outside_empty
#print axioms comparison
end
end CunninghamChain.JonesParameterScales
