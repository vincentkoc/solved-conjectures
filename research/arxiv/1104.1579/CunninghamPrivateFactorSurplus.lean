import CunninghamOrbitSampleSize
import CunninghamPrivateFactorDeficit

/-! An upper-tail union bound for the total number of prime divisors at
all selected sites. The seed itself is counted whenever it divides a term. -/
namespace CunninghamChain.PrivateFactors
open Finset ElliottHalberstamConjecture PrimeSeedSieve
open scoped Classical
noncomputable section

def surplus (x H : ℕ) (threshold : ℝ) := x.primesLE.filter fun p =>
  ∃ b : Bool, ∃ i∈Icc 1 H, threshold < ((site b p i).primeFactors.card:ℝ)

theorem finite_surplus (x H y C : ℕ) (t : ℝ) (tp : 0<t) (hy : 1<y)
    (size : ∀ p∈x.primesLE, ∀ b : Bool, ∀ i≤H, site b p i ≤ y^C) :
    let U := mass y.primesLE
    let B := ∑ k∈Icc 1 (y*y),E x k
    ((surplus x H (U+t+C+2)).card:ℝ)*t^2 ≤ 2*H*(x.primeCounting*U+(3+2*U)*B) := by
  let I := (univ : Finset Bool) ×ˢ Icc 1 H
  let U := mass y.primesLE
  let μ (z : Bool×ℕ) := mass (admissible z.1 z.2 y)
  let v (p : ℕ) (z : Bool×ℕ) := μ z-hits z.1 z.2 y p
  let B := ∑ k∈Icc 1 (y*y),E x k
  let V := x.primeCounting*U+(3+2*U)*B
  have ml (z : Bool×ℕ) : μ z ≤ U :=
    sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
  have nn : 0≤B := sum_nonneg fun k hk => E_nonneg x k (mem_Icc.mp hk).1
  have each (z : Bool×ℕ) (_ : z∈I) : ∑ p∈x.primesLE,(v p z-0)^2 ≤ V := by
    have m := residue_variance x y (admissible z.1 z.2 y)
      (fun q hq => Nat.prime_of_mem_primesLE (mem_filter.mp hq).1)
      (fun q hq => (Nat.mem_primesLE.mp (mem_filter.mp hq).1).1) (residue z.1 z.2)
      (fun q hq => (mem_filter.mp hq).2)
    change ∑ p∈x.primesLE,(hits z.1 z.2 y p-μ z)^2 ≤ x.primeCounting*μ z+(3+2*μ z)*B at m
    simp only [v,sub_zero]
    simp_rw [show ∀ p, (μ z-hits z.1 z.2 y p)^2=(hits z.1 z.2 y p-μ z)^2 by intro;ring]
    apply m.trans
    dsimp only [V]
    gcongr <;> exact ml z
  have sub : surplus x H (U+t+C+2) ⊆ x.primesLE.filter fun p => ∃ z∈I,v p z<0-t := by
    intro p hp
    unfold surplus at hp
    simp only [mem_filter] at hp
    obtain ⟨mem,b,i,hi,lt⟩ := hp
    have h := all_factors_le (Nat.prime_of_mem_primesLE mem) hy b (size p mem b i (mem_Icc.mp hi).2)
    have hz := ml (b,i)
    refine mem_filter.mpr ⟨mem,(b,i),mem_product.mpr ⟨mem_univ _,hi⟩,?_⟩
    change μ (b,i)-hits b i y p < 0-t
    linarith
  have bound := deficit_union_bound x.primesLE I v 0 t V tp each
  have eq : I.card=2*H := by simp [I,Nat.card_Icc]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sub)) (sq_nonneg _)).trans
    (by simpa only [eq,Nat.cast_mul,Nat.cast_ofNat] using bound)

#print axioms finite_surplus
end
end CunninghamChain.PrivateFactors
