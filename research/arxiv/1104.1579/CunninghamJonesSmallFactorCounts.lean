import CunninghamJonesSmallFactorWindows

/-! Counting all positive degree indices with a bounded-degree rational factor. -/
namespace CunninghamChain.JonesSlope
open Finset Polynomial
open scoped Polynomial

noncomputable def badDegrees (D t : ℕ) : Finset ℕ := by
  classical exact (Icc 1 ((t+1)*D)).filter (SmallFactor D t)

theorem mem_bad {D t j : ℕ} (ht : 3≤t) (ot : Odd t) :
    j∈badDegrees D t ↔ SmallFactor D t j := by
  classical
  constructor
  · intro h;exact (mem_filter.mp h).2
  · intro h
    obtain ⟨d,c,_,dd,_,_,jd,_⟩ := locate_factor ht ot h
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨h.1,jd.trans (Nat.mul_le_mul_left _ dd)⟩,h⟩

def tailBound (D B : ℕ) := D*2^((B+1)*D)*(3*D+2)

/-- For fixed D and B, only boundedly many degree indices with B j ≥ t can have
a factor of degree at most D. The bound is independent of the odd parameter t. -/
theorem bounded_tail (D B : ℕ) {t : ℕ} (ht : 3≤t) (ot : Odd t) :
    ((badDegrees D t).filter (fun j => t≤B*j)).card ≤ tailBound D B := by
  classical
  let C := 2^((B+1)*D)
  let pairs := (Icc 1 D) ×ˢ (Icc 1 C)
  let window (p : ℕ×ℕ) := Icc (endpoint t p.1 p.2-(3*p.1+1)) (endpoint t p.1 p.2)
  have cover : (badDegrees D t).filter (fun j => t≤B*j) ⊆ pairs.biUnion window := by
    intro j hj
    obtain ⟨bad,band⟩ := mem_filter.mp hj
    obtain ⟨d,c,dp,dd,big,_,_,l,r,lim⟩ := locate_factor ht ot ((mem_bad ht ot).mp bad)
    have cap : c≤C := (lim B band).trans
      (Nat.pow_le_pow_right (by decide : 0<2) (Nat.mul_le_mul_left _ dd))
    apply mem_biUnion.mpr
    exact ⟨(d,c),mem_product.mpr ⟨mem_Icc.mpr ⟨dp,dd⟩,mem_Icc.mpr ⟨by omega,cap⟩⟩,
      mem_Icc.mpr ⟨by dsimp;omega,l⟩⟩
  have size (p : ℕ×ℕ) (hp : p∈pairs) : (window p).card≤3*D+2 := by
    have dd := (mem_Icc.mp (mem_product.mp hp).1).2
    dsimp [window]
    rw [Nat.card_Icc]
    omega
  calc
    _ ≤ (pairs.biUnion window).card := card_le_card cover
    _ ≤ ∑ p ∈ pairs,(window p).card := card_biUnion_le
    _ ≤ ∑ _p ∈ pairs,(3*D+2) := sum_le_sum size
    _ = _ := by simp [pairs,C,tailBound]

/-- The complementary initial segment has length at most t/B, including all indices
below the proportional range. As a result this counts every exceptional degree. -/
theorem all_degree_count (D : ℕ) {B t : ℕ} (bp : 0<B) (ht : 3≤t) (ot : Odd t) :
    (badDegrees D t).card ≤ t/B+tailBound D B := by
  classical
  let tail := (badDegrees D t).filter (fun j => t≤B*j)
  have cover : badDegrees D t ⊆ Icc 1 (t/B) ∪ tail := by
    intro j hj
    by_cases band : t≤B*j
    · exact mem_union_right _ (mem_filter.mpr ⟨hj,band⟩)
    · apply mem_union_left _ (mem_Icc.mpr ⟨((mem_bad ht ot).mp hj).1,?_⟩)
      exact (Nat.le_div_iff_mul_le bp).mpr (by rw [Nat.mul_comm];omega)
  calc
    _ ≤ (Icc 1 (t/B) ∪ tail).card := card_le_card cover
    _ ≤ (Icc 1 (t/B)).card+tail.card := card_union_le ..
    _ ≤ _ := by simpa only [Nat.card_Icc,Nat.add_sub_cancel] using
                  Nat.add_le_add_left (bounded_tail D B ht ot) (t/B)

#print axioms mem_bad
#print axioms bounded_tail
#print axioms all_degree_count
end CunninghamChain.JonesSlope
