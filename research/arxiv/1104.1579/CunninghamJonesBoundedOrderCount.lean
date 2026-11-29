import CunninghamJonesJointFactorOrders
import CunninghamJonesUniformDivisors
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Coefficients with a small common divisor in either degree condition. -/
namespace CunninghamChain.JonesOrderSparsity
open ArithmeticFunction Finset Filter Topology
open scoped Classical

/-- An existential condition over all positive degrees, with no upper degree cutoff. -/
def exceptional (B m : ℕ) : Prop := 3 ≤ m ∧ ∃ j : ℕ, 0 < j ∧
    ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) ∧
    (j.gcd (carmichael m) ≤ B ∨ (j+1).gcd (carmichael (m-1)) ≤ B)

noncomputable def exceptionsThrough (B N : ℕ) := (range (N+1)).filter (exceptional B)

private def candidates (u e : ℕ) : Finset ℕ :=
  ((u^(2*e)-1).divisors.image (u*·)) ∪ ((u^e-1).divisors.image (·+1))

private theorem covered {B N m : ℕ} (mem : m ∈ exceptionsThrough B N) :
    ∃ u ∈ Icc 1 N.sqrt, ∃ e ∈ Icc 1 B, m ∈ candidates u e := by
  obtain ⟨range,hm,j,hj,red,small⟩ := mem_filter.mp mem
  have mN := Nat.le_of_lt_succ (mem_range.mp range)
  obtain ⟨u,v,hu,le,prod,cop,a,b⟩ := factor_orders hm hj red
  have size : u*u ≤ N := (Nat.mul_le_mul_left u le).trans (prod ▸ mN)
  refine ⟨u,mem_Icc.mpr ⟨by omega,Nat.le_sqrt.mpr size⟩,?_⟩
  rcases small with left|right
  · let e := j.gcd (carmichael m)
    have pos : 0 < e := Nat.gcd_pos_of_pos_left _ hj
    have one := Nat.one_lt_pow (by omega : 2*e ≠ 0) hu
    refine ⟨e,mem_Icc.mpr ⟨pos,left⟩,mem_union_left _ (mem_image.mpr ⟨v,?_,prod⟩)⟩
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' one.le).mp a.symm,by omega⟩
  · let e := (j+1).gcd (carmichael (m-1))
    have pos : 0 < e := Nat.gcd_pos_of_pos_left _ (Nat.succ_pos j)
    have one := Nat.one_lt_pow pos.ne' hu
    refine ⟨e,mem_Icc.mpr ⟨pos,right⟩,mem_union_right _ (mem_image.mpr ⟨m-1,?_,by omega⟩)⟩
    exact Nat.mem_divisors.mpr ⟨(Nat.modEq_iff_dvd' one.le).mp b.symm,by omega⟩

private theorem candidate_count {N B K u e : ℕ} (hK : 0 < K)
    (hN : 2^(2^(3*(K*(B+1)))) ≤ N) (hu : u ∈ Icc 1 N.sqrt) (he : e ∈ Icc 1 B) :
    (candidates u e).card ≤ 2 * Nat.nthRoot K N := by
  obtain ⟨hup,bound⟩ := mem_Icc.mp hu
  obtain ⟨hep,eB⟩ := mem_Icc.mp he
  have u2 : u^2 ≤ N := by simpa only [sq] using Nat.le_sqrt.mp bound
  have Npos : 0 < N := (Nat.pow_pos (by decide : 0 < 2)).trans_le hN
  have large : u^(2*e)-1 ≤ N^B := (Nat.sub_le _ _).trans (by
    rw [pow_mul]
    exact (Nat.pow_le_pow_left u2 e).trans (Nat.pow_le_pow_right Npos eB))
  have small : u^e-1 ≤ N^B := (Nat.sub_le_sub_right (Nat.pow_le_pow_right hup (by omega : e ≤ 2*e)) _).trans large
  have div (n : ℕ) (sz : n ≤ N^B) : n.divisors.card ≤ Nat.nthRoot K N := by
    rcases Nat.eq_zero_or_pos n with rfl|pos
    · simp
    exact (Nat.le_nthRoot_iff hK.ne').mpr (divisors_pow_le hK pos sz hN)
  apply (card_union_le ..).trans
  have a : ((u^(2*e)-1).divisors.image (u*·)).card ≤ Nat.nthRoot K N := card_image_le.trans (div _ large)
  have b : ((u^e-1).divisors.image (·+1)).card ≤ Nat.nthRoot K N := card_image_le.trans (div _ small)
  exact (Nat.add_le_add a b).trans_eq (by omega)

/-- Count each coefficient only once, across every positive degree satisfying either cutoff. -/
theorem coefficient_count {N B K : ℕ} (hK : 0 < K) (hN : 2^(2^(3*(K*(B+1)))) ≤ N) :
    (exceptionsThrough B N).card ≤ 2*B*N.sqrt*Nat.nthRoot K N := by
  let U := Icc 1 N.sqrt
  let E := Icc 1 B
  have sub : exceptionsThrough B N ⊆ U.biUnion (fun u => E.biUnion (candidates u)) := by
    intro m hm
    obtain ⟨u,hu,e,he,h⟩ := covered hm
    exact mem_biUnion.mpr ⟨u,hu,mem_biUnion.mpr ⟨e,he,h⟩⟩
  have bound (u : ℕ) (hu : u ∈ U) : (E.biUnion (candidates u)).card ≤ B*(2*Nat.nthRoot K N) := by
    apply card_biUnion_le.trans
    exact (sum_le_sum (fun e he => candidate_count hK hN hu he)).trans_eq (by simp)
  apply (card_le_card sub).trans (card_biUnion_le.trans ?_)
  exact (sum_le_sum bound).trans_eq (by simp [U]; ring)

#print axioms coefficient_count

/-- For any fixed cutoff and any positive ε the count is eventually at most 2B N^(1/2+ε). -/
theorem fixed_cutoff_bound (B : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ((exceptionsThrough B N).card:ℝ) ≤
      2*B*(N:ℝ)^((1:ℝ)/2+ε) := by
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hε
  let K := k+1
  have hK : 0 < K := Nat.succ_pos k
  filter_upwards [eventually_ge_atTop (2^(2^(3*(K*(B+1))))),eventually_ge_atTop 1] with N hN one
  have hp : (1:ℝ) ≤ N := by exact_mod_cast one
  have root (x n : ℕ) (hn : 0 < n) (pow : x^n ≤ N) : (x:ℝ) ≤ (N:ℝ)^((n:ℝ)⁻¹) := by
    apply (Real.le_rpow_inv_iff_of_pos (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast hn)).mpr
    rw [Real.rpow_natCast]
    exact_mod_cast pow
  have sqrt : (N.sqrt:ℝ) ≤ (N:ℝ)^((1:ℝ)/2) := by
    simpa [one_div] using root _ 2 (by decide) (Nat.sqrt_le' N)
  have eps : (Nat.nthRoot K N:ℝ) ≤ (N:ℝ)^ε := by
    apply (root _ K hK (Nat.pow_nthRoot_le (Or.inl hK.ne'))).trans
    exact Real.rpow_le_rpow_of_exponent_le hp (by simpa [one_div,K] using hk.le)
  have bound := coefficient_count hK hN
  calc
    ((exceptionsThrough B N).card:ℝ) ≤ 2*B*N.sqrt*Nat.nthRoot K N := by exact_mod_cast bound
    _ ≤ 2*B*((N:ℝ)^((1:ℝ)/2))*((N:ℝ)^ε) := by gcongr
    _ = 2*B*(N:ℝ)^((1:ℝ)/2+ε) := by rw [Real.rpow_add (by linarith : (0:ℝ)<N)]; ring

#print axioms fixed_cutoff_bound
end CunninghamChain.JonesOrderSparsity
