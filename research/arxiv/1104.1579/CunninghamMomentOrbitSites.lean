import CunninghamMixedPrimeMoments
import CunninghamAllFactorCount
import CunninghamPrivateFactorMass

/-! Above the determinant cutoff, distinct sites have distinct unit
roots. Omitting the remaining prime divisors costs a bounded number
per site at an ordinary prime seed and fixed height exponent. -/
namespace CunninghamChain.OrbitMoments
open Finset PrivateFactors
open scoped Classical
noncomputable section

theorem root_iff_site (b : Bool) (i : ℕ) {p q : ℕ} (pos : 0<p) (qp : q.Prime) (odd : q≠2) :
    (p:ZMod q)=residue b i q ↔ q∣site b p i := by
  let _ : Fact q.Prime := ⟨qp⟩
  have nz : (2:ZMod q)≠0 := by
    intro z
    exact odd ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using z)))
  have affine := congrArg (Int.cast : ℤ→ZMod q) (term_affine b pos i)
  simp only [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] at affine
  change (site b p i:ZMod q)=_ at affine
  rw [←ZMod.natCast_eq_zero_iff,affine,residue,←div_eq_mul_inv,eq_div_iff (pow_ne_zero i nz)]
  rw [mul_comm (p:ZMod q)]
  exact eq_neg_iff_add_eq_zero

theorem roots_distinct (b c : Bool) {H i j q : ℕ} (hi : i∈Icc 1 H) (hj : j∈Icc 1 H)
    (apart : b=c → i≠j) (qp : q.Prime) (large : cutoff H<q) :
    residue b i q≠residue c j q := by
  let _ : NeZero q := ⟨qp.ne_zero⟩
  let p := (residue b i q).val+q
  have pos : 0<p := (Nat.le_add_left ..).trans_lt' qp.pos
  have pp : (p:ZMod q)=residue b i q := by simp [p]
  have two : 2≤cutoff H := by unfold cutoff; nlinarith [Nat.one_le_two_pow (n:=H)]
  have odd : q≠2 := by omega
  intro eq
  exact private_divisor pos b c (mem_Icc.mp hi).1 (mem_Icc.mp hj).1 (mem_Icc.mp hi).2 (mem_Icc.mp hj).2 apart large
    ((root_iff_site b i pos qp odd).mp pp) ((root_iff_site c j pos qp odd).mp (pp.trans eq))

def siteScore (H y : ℕ) (b : Bool) (i p : ℕ) := score (moduli H y) (fun q => {residue b i q}) p

theorem site_sandwich (H y C : ℕ) (b : Bool) {p i : ℕ} (pp : p.Prime) (hi : i∈Icc 1 H)
    (hy : 1<y) (size : site b p i≤y^C) :
    siteScore H y b i p ≤ ((privatePrimes p H b i).card:ℝ) ∧
    ((site b p i).primeFactors.card:ℝ) ≤ siteScore H y b i p+C+(cutoff H+3:ℕ) := by
  let A := (moduli H y).filter fun q : ℕ => (p:ZMod q)=residue b i q
  let V := (admissible b i y).filter fun q : ℕ => (p:ZMod q)=residue b i q
  have count : siteScore H y b i p=(A.card:ℝ) := by simp [siteScore,score,A,sum_boole]
  have old : hits b i y p=(V.card:ℝ) := by simp [hits,V,indicator,sum_boole]
  rw [count]
  constructor
  · apply Nat.cast_le.mpr (card_le_card ?_)
    intro q hq
    obtain ⟨mem,h⟩ := mem_filter.mp hq
    exact residue_mem_private b (mem_Icc.mp hi).1 (mem_Icc.mp hi).2 pp
      (Nat.prime_of_mem_primesLE (mem_filter.mp mem).1) (mem_filter.mp mem).2 h
  · have sub : V⊆A∪range (cutoff H+1) := by
      intro q h
      obtain ⟨mem,eq⟩ := mem_filter.mp h
      by_cases gt : cutoff H<q
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp mem).1,gt⟩,eq⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    have le : V.card ≤ A.card+(cutoff H+1) := (card_le_card sub).trans (by simpa using card_union_le A (range (cutoff H+1)))
    have h := all_factors_le pp hy b size
    rw [old] at h
    have le' := (Nat.cast_le (α:=ℝ)).mpr le
    push_cast at le' ⊢
    linarith

#print axioms root_iff_site
#print axioms roots_distinct
#print axioms site_sandwich
end
end CunninghamChain.OrbitMoments
