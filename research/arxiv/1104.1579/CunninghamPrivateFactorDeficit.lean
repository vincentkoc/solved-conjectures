import CunninghamPrivateFactorResidues
import CunninghamPrivateFactorMass
import CunninghamPrimeResidueVariance
import CunninghamPrimeDeficitUnion

/-! A finite-sample deficit bound across all positive sites of both orbits. -/
namespace CunninghamChain.PrivateFactors
open Finset ElliottHalberstamConjecture
open scoped Classical
noncomputable section

def deficient (x H : ℕ) (threshold : ℝ) := x.primesLE.filter fun p =>
  ∃ b : Bool, ∃ i∈Icc 1 H, ((privatePrimes p H b i).card:ℝ) < threshold

theorem finite_deficit (x H y : ℕ) (t : ℝ) (tp : 0<t) :
    let μ := mass (moduli H y)
    let B := ∑ k∈Icc 1 (y*y),E x k
    ((deficient x H (μ-t)).card:ℝ)*t^2 ≤ 2*H*(x.primeCounting*μ+(3+2*μ)*B) := by
  let S := moduli H y
  let I := (univ : Finset Bool) ×ˢ Icc 1 H
  let μ := mass S
  let v (p : ℕ) (z : Bool×ℕ) := ∑ q∈S,
    indicator (fun (n k : ℕ) => (n:ZMod k)=residue z.1 z.2 k) p q
  let B := ∑ k∈Icc 1 (y*y),E x k
  let V := x.primeCounting*μ+(3+2*μ)*B
  have spec {q : ℕ} (hq : q∈S) : q.Prime ∧ q≤y ∧ cutoff H<q :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp hq).1).2,(Nat.mem_primesLE.mp (mem_filter.mp hq).1).1,(mem_filter.mp hq).2⟩
  have each (z : Bool×ℕ) (hz : z∈I) : ∑ p∈x.primesLE,(v p z-μ)^2 ≤ V := by
    obtain ⟨ip,ih⟩ := mem_Icc.mp (mem_product.mp hz).2
    exact residue_variance x y S (fun q h => (spec h).1) (fun q h => (spec h).2.1) _
      (fun q h => residue_unit z.1 ip ih (spec h).1 (spec h).2.2)
  have part {p : ℕ} (pp : p.Prime) (z : Bool×ℕ) (hz : z∈I) : v p z ≤ (privatePrimes p H z.1 z.2).card := by
    obtain ⟨ip,ih⟩ := mem_Icc.mp (mem_product.mp hz).2
    simp only [v,indicator,sum_boole]
    apply Nat.cast_le.mpr (card_le_card ?_)
    intro q hq
    obtain ⟨mem,hit⟩ := mem_filter.mp hq
    exact residue_mem_private z.1 ip ih pp (spec mem).1 (spec mem).2.2 hit
  have sub : deficient x H (μ-t) ⊆ x.primesLE.filter (fun p => ∃ z∈I,v p z<μ-t) := by
    intro p hp
    unfold deficient at hp
    simp only [mem_filter] at hp
    obtain ⟨mem,b,i,hi,lt⟩ := hp
    have hz : (b,i)∈I := mem_product.mpr ⟨mem_univ _,hi⟩
    exact mem_filter.mpr ⟨mem,(b,i),hz,(part (Nat.prime_of_mem_primesLE mem) _ hz).trans_lt lt⟩
  have bound := deficit_union_bound x.primesLE I v μ t V tp each
  have eq : I.card=2*H := by simp [I,Nat.card_Icc]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (sq_nonneg _)).trans
    (by simpa only [eq,Nat.cast_mul,Nat.cast_ofNat] using bound)

#print axioms finite_deficit
end
end CunninghamChain.PrivateFactors
