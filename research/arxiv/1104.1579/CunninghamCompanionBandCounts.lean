import CunninghamThreeFactorMultiplicity

/-! The discrete penalty billed to a single rough successor. -/
namespace CunninghamChain.ThreeFactor
open Finset
open scoped Classical
noncomputable section

def divisorCount (K : Finset ℕ) (n : ℕ) := (K.filter fun q => q∣n).card
def repeatedCount (K : Finset ℕ) (n : ℕ) := (K.filter fun q => q^2∣n).card

theorem divisor_penalty {h n : ℕ} (hh : 2≤h) (nz : n≠0)
    (rough : ∀ q : ℕ,q.Prime → q∣n → h^6≤q) :
    (∑ q∈n.primeFactors,penalty h q) =
      5*divisorCount (band h 6 8) n+4*divisorCount (band h 8 12) n+
        2*divisorCount (band h 12 16) n := by
  have hp : 0<h := by omega
  have count (a b : ℕ) : (∑ q∈n.primeFactors, if q∈band h a b then 1 else 0) =
      divisorCount (band h a b) n := by
    have eq : n.primeFactors.filter (fun q => q∈band h a b) = (band h a b).filter (fun q => q∣n) := by
      ext q
      simp only [mem_filter,Nat.mem_primeFactors]
      constructor
      · rintro ⟨⟨_,dv,_⟩,m⟩
        exact ⟨m,dv⟩
      · rintro ⟨m,dv⟩
        exact ⟨⟨((mem_band hp).mp m).1,dv,nz⟩,m⟩
    rw [←sum_filter,eq]
    simp [divisorCount]
  have f (q : ℕ) (mem : q∈n.primeFactors) : penalty h q =
      5*(if q∈band h 6 8 then 1 else 0)+4*(if q∈band h 8 12 then 1 else 0)+
        2*(if q∈band h 12 16 then 1 else 0) := by
    have pp := Nat.prime_of_mem_primeFactors mem
    have lo := rough q pp (Nat.dvd_of_mem_primeFactors mem)
    have h₁ := Nat.pow_le_pow_right hp (by decide : 8≤12)
    have h₂ := Nat.pow_le_pow_right hp (by decide : 12≤16)
    simp only [penalty,mem_band hp,pp,true_and,lo]
    split_ifs <;> omega
  rw [sum_congr rfl f,sum_add_distrib,sum_add_distrib,←mul_sum,←mul_sum,←mul_sum,count,count,count]

/-- Every rough companion pays the three-factor indicator, the distinct-prime
penalty, or a repeated prime from one of the three marked bands. -/
theorem cover_by_band_counts {h n : ℕ} (hh : 2≤h) (np : 0<n) (size : n≤2*h^48+1)
    (rough : ∀ q : ℕ,q.Prime → q∣n → h^6≤q) :
    8 ≤ (if n.primeFactorsList.length≤3 then 8 else 0) +
      5*divisorCount (band h 6 8) n + 4*divisorCount (band h 8 12) n +
      2*divisorCount (band h 12 16) n + 8*(repeatedCount (band h 6 8) n +
        repeatedCount (band h 8 12) n + repeatedCount (band h 12 16) n) := by
  split_ifs with few
  · omega
  by_cases simple : ∀ q∈n.primeFactors, q<h^16 → ¬q^2∣n
  · have bound := distinct_penalty_ge_eight hh np size rough simple (by omega)
    rw [divisor_penalty hh np.ne' rough] at bound
    omega
  · push Not at simple
    obtain ⟨q,mem,small,pow⟩ := simple
    have hp : 0<h := by omega
    have pr := Nat.prime_of_mem_primeFactors mem
    have lo := rough q pr (Nat.dvd_of_mem_primeFactors mem)
    have positive (a b : ℕ) (ha : h^a≤q) (hb : q<h^b) : 0<repeatedCount (band h a b) n :=
      card_pos.mpr ⟨q,mem_filter.mpr ⟨(mem_band hp).mpr ⟨pr,ha,hb⟩,pow⟩⟩
    by_cases s₁ : q<h^8
    · have := positive 6 8 lo s₁
      omega
    by_cases s₂ : q<h^12
    · have := positive 8 12 (by omega) s₂
      omega
    · have := positive 12 16 (by omega) small
      omega

#print axioms divisor_penalty
#print axioms cover_by_band_counts
end
end CunninghamChain.ThreeFactor
