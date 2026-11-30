import CunninghamJonesShiftedDivisorSums

/-! A common large divisor of two distinct shifted prime factors is rare among all degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Finset Nat Real
open scoped Classical
noncomputable section

def shiftedMultipleCover (Y X : ℕ) :=
  ((Icc 1 X).filter (Y≤·)).biUnion fun d => (Icc 1 X).biUnion fun u =>
    (Icc 1 X).biUnion fun v => positiveMultiples X ((d*u+1)*(d*v+1))

theorem shifted_cover_count (Y X : ℕ) :
    (Y:ℝ)*(shiftedMultipleCover Y X).card≤(X:ℝ)*(1+Real.log X)^3 := by
  let S := Icc 1 X
  let D := S.filter (Y≤·)
  let U := fun d u v => positiveMultiples X ((d*u+1)*(d*v+1))
  have count : (shiftedMultipleCover Y X).card≤∑ d∈D,∑ u∈S,∑ v∈S,(U d u v).card := by
    refine card_biUnion_le.trans (sum_le_sum fun d _ => ?_)
    refine card_biUnion_le.trans (sum_le_sum fun u _ => ?_)
    exact card_biUnion_le
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr count : ((shiftedMultipleCover Y X).card:ℝ)≤_) (Nat.cast_nonneg (α:=ℝ) Y)
  push_cast at h
  simp only [mul_sum] at h
  let f := fun d u v : ℕ => ((X:ℝ)*(d:ℝ)⁻¹)*(u:ℝ)⁻¹*(v:ℝ)⁻¹
  have bound : (Y:ℝ)*(shiftedMultipleCover Y X).card≤∑ d∈D,∑ u∈S,∑ v∈S,f d u v := by
    apply h.trans
    exact sum_le_sum fun d hd => sum_le_sum fun u hu => sum_le_sum fun v hv =>
      shifted_product_weight (mem_filter.mp hd).2 (mem_Icc.mp (mem_filter.mp hd).1).1 (mem_Icc.mp hu).1 (mem_Icc.mp hv).1
  have add : (∑ d∈D,∑ u∈S,∑ v∈S,f d u v)≤∑ d∈S,∑ u∈S,∑ v∈S,f d u v := by
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro d _ _
    exact sum_nonneg (fun u _ => sum_nonneg fun v _ => by dsimp [f];positivity)
  let H := ∑ v∈S,(v:ℝ)⁻¹
  have total : (∑ d∈S,∑ u∈S,∑ v∈S,f d u v)=(X:ℝ)*H^3 := by
    dsimp [H,f]
    simp only [pow_succ,pow_zero,one_mul,sum_mul,mul_sum,mul_assoc]
    apply sum_congr rfl;intro d _
    apply sum_congr rfl;intro u _
    apply sum_congr rfl;intro v _
    ring
  exact (bound.trans add).trans (total.le.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) (reciprocal_sum_bound X) 3) (Nat.cast_nonneg _)))

theorem shifted_cover_witness {Y X j p q : ℕ} (jp : 0<j) (jx : j≤X) (pp : p.Prime)
    (qp : q.Prime) (ne : p≠q) (pj : p∣j) (qj : q∣j) (large : Y≤(p-1).gcd (q-1)) :
    j∈shiftedMultipleCover Y X := by
  let d := (p-1).gcd (q-1)
  have pl := pp.two_le
  have ql := qp.two_le
  have dx : d≤X := (Nat.le_of_dvd (by omega : 0<p-1) (Nat.gcd_dvd_left ..)).trans ((Nat.sub_le ..).trans ((Nat.le_of_dvd jp pj).trans jx))
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ (by omega)
  obtain ⟨u,ue⟩ := Nat.gcd_dvd_left (p-1) (q-1)
  obtain ⟨v,ve⟩ := Nat.gcd_dvd_right (p-1) (q-1)
  change p-1=d*u at ue
  change q-1=d*v at ve
  have ux : u≤X := (Nat.le_mul_of_pos_left u dp).trans (ue ▸ (Nat.sub_le ..).trans ((Nat.le_of_dvd jp pj).trans jx))
  have vx : v≤X := (Nat.le_mul_of_pos_left v dp).trans (ve ▸ (Nat.sub_le ..).trans ((Nat.le_of_dvd jp qj).trans jx))
  have up : 0<u := by by_contra! h;have := Nat.eq_zero_of_le_zero h;simp_all;omega
  have vp : 0<v := by by_contra! h;have := Nat.eq_zero_of_le_zero h;simp_all;omega
  refine mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨dp,dx⟩,large⟩,mem_biUnion.mpr ⟨u,mem_Icc.mpr ⟨up,ux⟩,mem_biUnion.mpr ⟨v,mem_Icc.mpr ⟨vp,vx⟩,?_⟩⟩⟩
  apply mem_filter.mpr
  refine ⟨mem_range.mpr (by omega),jp.ne',?_⟩
  rw [←ue,←ve,Nat.sub_add_cancel (by omega),Nat.sub_add_cancel (by omega)]
  exact ((Nat.coprime_primes pp qp).mpr ne).mul_dvd_of_dvd_of_dvd pj qj

#print axioms shifted_cover_count
#print axioms shifted_cover_witness
end
end CunninghamChain.JonesFactorCounting
