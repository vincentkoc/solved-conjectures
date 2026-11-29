import CunninghamPrimeSieveBlocks

/-! Distribution of a prime across pairwise coprime moduli, allowing a
prescribed unit class modulo a prime power as well as squarefree sieve levels. -/
namespace CunninghamChain.PrimeModulusSieve
open Finset ElliottHalberstamConjecture
open scoped Classical
noncomputable section

theorem prime_system_count {ι : Type*} [Fintype ι] (x : ℕ)
    (m : ι → ℕ) (pos : ∀ i, 0 < m i) (pair : Pairwise (fun i j => (m i).Coprime (m j)))
    (b : (i : ι) → Finset (ZMod (m i))) (units : ∀ i, ∀ a ∈ b i, IsUnit a) :
    |(((x.primesLE.filter (fun n : ℕ => ∀ i, (n : ZMod (m i)) ∈ b i)).card : ℝ) -
      (∏ i, ((b i).card : ℝ)) * (x.primeCounting / ((∏ i, m i).totient : ℝ)))| ≤
      (∏ i, ((b i).card : ℝ)) * E x (∏ i, m i) := by
  classical
  let M := ∏ i, m i
  let : NeZero M := ⟨(prod_pos (fun i _ => pos i)).ne'⟩
  let e := ZMod.prodEquivPi m pair
  let C : Finset (ZMod M) := (Fintype.piFinset b).map e.symm.toEquiv.toEmbedding
  have size : (C.card : ℝ) = ∏ i, ((b i).card : ℝ) := by
    simp only [C, card_map, Fintype.card_piFinset, Nat.cast_prod]
  have live (n : ℕ) : (n : ZMod M) ∈ C ↔ ∀ i, (n : ZMod (m i)) ∈ b i := by
    change (n : ZMod M) ∈ (Fintype.piFinset b).map e.symm.toEquiv.toEmbedding ↔ _
    rw [Finset.mem_map_equiv]
    change e (n : ZMod M) ∈ Fintype.piFinset b ↔ _
    rw [Fintype.mem_piFinset, map_natCast]
    rfl
  have cop (a : ZMod M) (mem : a ∈ C) : IsUnit a := by
    obtain ⟨v,hv,rfl⟩ := mem_map.mp mem
    exact (Pi.isUnit_iff.mpr (fun i => units i _ (Fintype.mem_piFinset.mp hv i))).map e.symm
  have one (a : ZMod M) : (x.primesLE.filter (fun n : ℕ => (n : ZMod M)=a)).card =
      x.primeCountingMod M a := by
    unfold Nat.primeCountingMod
    congr 1
    ext n
    simp only [mem_filter, Nat.mem_primesLE, mem_range, Nat.lt_succ_iff, and_assoc]
  simp_rw [← live]
  rw [← size, ← sum_card_fiberwise_eq_card_filter x.primesLE C (fun n : ℕ => (n : ZMod M)), Nat.cast_sum]
  simp_rw [one]
  rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g := fun _ => E x M) (fun a ha => ?_)).trans_eq (by simp [M])
  obtain ⟨a,rfl⟩ := cop a ha
  exact le_ciSup_of_le (Finite.bddAbove_range _) a le_rfl

#print axioms prime_system_count
end
end CunninghamChain.PrimeModulusSieve
