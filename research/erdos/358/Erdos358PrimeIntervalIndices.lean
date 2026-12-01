import Erdos358ConsecutiveWheelBlock
import FormalConjectures.ErdosProblems.«358»

/-! Transfer a prime interval to the positive-index representation counted in Erdős 358. -/

open Finset

namespace Erdos358Wheel

theorem prime_indices {l u : ℕ} (hl : l.Prime) (hu : u.Prime) (hlo : 2 < l) (hle : l ≤ u) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧
      (Icc a b).card = (primeInterval l u).card ∧
      ∑ j ∈ Icc a b, Nat.nth Nat.Prime j = ∑ p ∈ primeInterval l u, p := by
  obtain ⟨a, ha⟩ := Nat.subset_range_nth (p := Nat.Prime) hl
  obtain ⟨b, hb⟩ := Nat.subset_range_nth (p := Nat.Prime) hu
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hab : a ≤ b := mono.le_iff_le.mp (ha.trans_le (hle.trans_eq hb.symm))
  have hap : 0 < a := by
    by_contra! hz
    rw [Nat.le_zero.mp hz,Nat.nth_prime_zero_eq_two] at ha
    omega
  have img : (Icc a b).image (Nat.nth Nat.Prime) = primeInterval l u := by
    ext p
    simp only [mem_image, mem_Icc, primeInterval, mem_filter]
    constructor
    · rintro ⟨j,⟨hj,hk⟩,rfl⟩
      exact ⟨⟨ha.symm.trans_le (mono.monotone hj), (mono.monotone hk).trans_eq hb⟩,
        Nat.prime_nth_prime j⟩
    · rintro ⟨⟨hj,hk⟩,hp⟩
      obtain ⟨j,rfl⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
      exact ⟨j,⟨mono.le_iff_le.mp (ha.trans_le hj),mono.le_iff_le.mp (hk.trans_eq hb.symm)⟩,rfl⟩
  refine ⟨a,b,hap,by omega,?_,?_⟩
  · rw [← img, card_image_of_injective _ mono.injective]
  · rw [← img, sum_image (fun a _ b _ h => mono.injective h)]

theorem finite_representations {N : ℕ} (hN : 0 < N) :
    (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) N).Finite := by
  refine ((Set.finite_Iic N).prod (Set.finite_Iic N)).subset ?_
  rintro ⟨u,v⟩ ⟨_,_,hs⟩
  have huv : u ≤ v := by
    by_contra! h
    rw [Finset.Icc_eq_empty h.not_ge, sum_empty] at hs
    omega
  have hsum : Nat.nth Nat.Prime v ≤ N := hs ▸ single_le_sum
    (fun (i : ℕ) (_ : i ∈ Icc u v) => Nat.zero_le (Nat.nth Nat.Prime i)) (mem_Icc.mpr ⟨huv,le_rfl⟩)
  have hv := ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le v).trans hsum
  exact ⟨huv.trans hv,hv⟩

/-- Distinct interval lengths yield distinct representations at the same target. -/
theorem count_lengths {N k : ℕ} (hN : 0 < N)
    (h : ∀ i : Fin k, ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (Icc a b).card = 2*(i.val+1) ∧
      ∑ j ∈ Icc a b, Nat.nth Nat.Prime j = N) :
    k ≤ Erdos358.f (Nat.nth Nat.Prime) N := by
  classical
  choose a b ha hb hlen hsum using h
  let e (i : Fin k) := (a i,b i)
  have hinj : Function.Injective e := by
    intro i j he
    have h1 : a i = a j := congrArg Prod.fst he
    have h2 : b i = b j := congrArg Prod.snd he
    have same := hlen i
    rw [h1,h2,hlen] at same
    exact Fin.ext (by omega)
  have sub : Set.range e ⊆ Erdos358.intervalRepresentations (Nat.nth Nat.Prime) N := by
    rintro _ ⟨i,rfl⟩
    exact ⟨ha i,hb i,(hsum i).symm⟩
  have hh := Set.ncard_le_ncard sub (finite_representations hN)
  rw [Set.ncard_range_of_injective hinj] at hh
  simpa only [Nat.card_fin, ← Nat.card_coe_set_eq, Erdos358.f] using hh

end Erdos358Wheel

#print axioms Erdos358Wheel.count_lengths
