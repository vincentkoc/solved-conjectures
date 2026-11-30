import Green53SparseTailRelations

/-! # The Hamming packing bound for a maximal set of tail labels -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53SyndromeRelationSampling
open scoped Classical

theorem tail_packing {n l t : ℕ} (Y : Fin n→Cube l) {J : Finset (Fin n)}
    (sep : tail_independent Y (2*t) J) : J.card.choose t≤2^l := by
  classical
  let f (U : Finset (Fin n)) := ∑ j∈U,Y j
  have inj : Set.InjOn f (↑(powersetCard t J) : Set (Finset (Fin n))) := by
    intro U hU V hV eqn
    obtain ⟨uJ,cu⟩ := mem_powersetCard.mp hU
    obtain ⟨vJ,cv⟩ := mem_powersetCard.mp hV
    let W := (U \ V)∪(V \ U)
    have within : W⊆J := union_subset (sdiff_subset.trans uJ) (sdiff_subset.trans vJ)
    have small : W.card≤2*t := by
      have hw := card_union_le (U \ V) (V \ U)
      have h₁ := card_le_card (sdiff_subset (s:=U) (t:=V))
      have h₂ := card_le_card (sdiff_subset (s:=V) (t:=U))
      dsimp [W]; omega
    have zero : ∑ j∈W,Y j=0 := by
      rw [show W=(U \ V)∪(V \ U) from rfl,sum_union (by apply disjoint_left.mpr; intro i hi hj; exact (mem_sdiff.mp hi).2 (mem_sdiff.mp hj).1)]
      rw [sum_sdiff_eq_sum_sdiff_iff.mpr eqn]
      ext i
      exact (show ∀ a : ZMod 2,a+a=0 from by decide) _
    have empty := sep W within small zero
    apply Subset.antisymm
    · intro j hj
      by_contra hv
      exact notMem_empty j (empty ▸ (mem_union_left (V \ U) (mem_sdiff.mpr ⟨hj,hv⟩) : j∈W))
    · intro j hj
      by_contra hu
      exact notMem_empty j (empty ▸ (mem_union_right (U \ V) (mem_sdiff.mpr ⟨hj,hu⟩) : j∈W))
  have count := (powersetCard t J).card_image_of_injOn inj
  have cap := ((powersetCard t J).image f).card_le_univ
  rw [count,card_powersetCard] at cap
  simpa [Fintype.card_pi,ZMod.card] using cap

theorem core_budget {m l t a : ℕ} (pos : 0<t) (rate : l≤a*t) (pack : m.choose t≤2^l) :
    m≤(2^a+1)*t := by
  by_contra! no
  have big : (t*2^a)^t<(m+1-t)^t := Nat.pow_lt_pow_left (by rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm (2^a)] at no; omega : t*2^a< m+1-t) (by omega)
  have small := (m.pow_sub_le_descFactorial t).trans_eq (Nat.descFactorial_eq_factorial_mul_choose m t)
  have h := Nat.mul_le_mul (Nat.factorial_le_pow t) (pack.trans (Nat.pow_le_pow_right (by decide) rate))
  rw [mul_pow,←pow_mul] at big
  omega

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.tail_packing
#print axioms Green53SyndromeRelationSampling.core_budget
