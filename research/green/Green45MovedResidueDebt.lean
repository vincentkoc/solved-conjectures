import Mathlib

/-! # The cost of changing prime residue classes in a multiple cover -/

namespace Green45MovedResidueDebt

open Finset

def Covers (h N : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ m ∈ Icc 1 N, h ≤ ((Icc 1 N).filter fun p => p.Prime ∧ a p ≡ m [MOD p]).card

def moved (N D : ℕ) (a : ℕ → ℕ) : Finset ℕ :=
  N.primesLE.filter fun p => ¬ p ∣ D ∧ ¬ a p ≡ 0 [MOD p]

/-- On multiples of D, every surviving homogeneous class comes from a divisor of
the unscaled witness. Primes dividing D are required to have changed class. -/
theorem point_debt {h N D m : ℕ} {a : ℕ → ℕ} (cover : Covers h N a)
    (avoid : ∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p])
    (hm : D*m ∈ Icc 1 N) :
    h - m.primeFactors.card ≤ ((moved N D a).filter fun p => a p ≡ D*m [MOD p]).card := by
  have bounds := mem_Icc.mp hm
  have dp : D ≠ 0 := by intro hd; simp [hd] at bounds
  have mp : m ≠ 0 := by intro he; simp [he] at bounds
  have sub : ((Icc 1 N).filter fun p => p.Prime ∧ a p ≡ D*m [MOD p]) ⊆
      m.primeFactors ∪ ((moved N D a).filter fun p => a p ≡ D*m [MOD p]) := by
    intro p hp
    obtain ⟨hI,pr,hit⟩ := mem_filter.mp hp
    have nd : ¬ p ∣ D := by
      intro div
      exact avoid p (Nat.mem_primeFactors.mpr ⟨pr,div,dp⟩)
        (hit.trans (dvd_mul_of_dvd_left div m).modEq_zero_nat)
    by_cases zero : a p ≡ 0 [MOD p]
    · have div := Nat.modEq_zero_iff_dvd.mp (hit.symm.trans zero)
      exact mem_union_left _ (Nat.mem_primeFactors.mpr ⟨pr,(pr.dvd_mul.mp div).resolve_left nd,mp⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨(mem_Icc.mp hI).2,pr⟩,nd,zero⟩,hit⟩)
  have le := (cover _ hm).trans ((card_le_card sub).trans (card_union_le ..))
  omega

/-- An arbitrary single switched class hits at most one witness per quotient. -/
theorem class_capacity {S : Finset ℕ} {X p D : ℕ} (a : ℕ)
    (subset : S ⊆ Icc 1 X) (pr : p.Prime) (unit : ¬ p ∣ D) :
    (S.filter fun m => a ≡ D*m [MOD p]).card ≤ X/p+1 := by
  rw [← card_range (X/p+1)]
  apply card_le_card_of_injOn (fun m : ℕ => m/p)
  · intro m hm
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_Icc.mp (subset (mem_filter.mp hm).1)).2))
  · intro m hm n hn eq
    have mods := Nat.ModEq.cancel_left_of_coprime ((pr.coprime_iff_not_dvd).mpr unit)
      ((mem_filter.mp hm).2.symm.trans (mem_filter.mp hn).2)
    change m % p = n % p at mods
    change m / p = n / p at eq
    have u := Nat.mod_add_div m p
    have v := Nat.mod_add_div n p
    rw [eq,mods] at u
    omega

/-- The total shortfall on any witness set is bounded by the capacity of the
remaining switched prime classes, even after a fixed dilation. -/
theorem capacity {h N D X : ℕ} {a : ℕ → ℕ} (cover : Covers h N a)
    (avoid : ∀ p ∈ D.primeFactors, ¬ a p ≡ 0 [MOD p])
    (pos : 0 < D) (fit : D*X ≤ N) {S : Finset ℕ} (subset : S ⊆ Icc 1 X) :
    ∑ m ∈ S, (h-m.primeFactors.card) ≤ ∑ p ∈ moved N D a, (X/p+1) := by
  classical
  calc
    _ ≤ ∑ m ∈ S, ((moved N D a).filter fun p => a p ≡ D*m [MOD p]).card := by
      apply sum_le_sum
      intro m hm
      have rng := mem_Icc.mp (subset hm)
      exact point_debt cover avoid (mem_Icc.mpr ⟨Nat.mul_pos pos rng.1,
        (Nat.mul_le_mul_left D rng.2).trans fit⟩)
    _ = ∑ p ∈ moved N D a, (S.filter fun m => a p ≡ D*m [MOD p]).card := by
      simp only [Finset.card_filter]
      rw [sum_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro p hp
      obtain ⟨mem,nd,_⟩ := mem_filter.mp hp
      exact class_capacity _ subset (Nat.mem_primesLE.mp mem).2 nd

end Green45MovedResidueDebt

#print axioms Green45MovedResidueDebt.Covers
#print axioms Green45MovedResidueDebt.moved
#print axioms Green45MovedResidueDebt.point_debt
#print axioms Green45MovedResidueDebt.class_capacity
#print axioms Green45MovedResidueDebt.capacity
