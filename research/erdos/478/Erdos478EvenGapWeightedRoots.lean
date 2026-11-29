import Erdos478EvenGapMixedMoments
import Erdos478EvenGapRootLifts
import Erdos478EvenGapPrimeBlocks
import Erdos478SeparableRootMean

/-! Pairwise moment estimates for reciprocal-weighted even factorial gaps. -/
namespace Erdos478.EvenGapBlocks
open Polynomial Finset Filter Topology EvenGapPolynomial RootMoments SplittingDensity
open GapVariance (weight mass)
noncomputable section

def obs (r : Nat.Primes) (p : ℕ) : ℝ :=
  if p=2 then 0 else weight r * RootMoments.roots (gapPoly (2*r.val)) p

theorem obs_nonneg (r : Nat.Primes) (p : ℕ) : 0≤obs r p := by
  unfold obs
  split_ifs
  · rfl
  · exact mul_nonneg (weight_bounds r).1.le (Nat.cast_nonneg _)

theorem obs_le_two (r : Nat.Primes) (p : ℕ) (pr : p.Prime) : obs r p≤2 := by
  let : Fact p.Prime := ⟨pr⟩
  have deg := SplittingDensity.gap_degree (show 0<2*r.val by have := r.prop.pos;omega)
  have bound := roots_le_degree deg.monic p
  rw [deg.natDegree_eq] at bound
  unfold obs
  split_ifs
  · norm_num
  · calc
      _ ≤ weight r * ((2*r.val:ℕ):ℝ) := mul_le_mul_of_nonneg_left bound (weight_bounds r).1.le
      _ = 2 := by
        have hz : (r.val:ℝ)≠0 := by exact_mod_cast r.prop.ne_zero
        change (1/(r.val:ℝ))*((2*r.val:ℕ):ℝ)=2
        push_cast
        field_simp

theorem obs_mean (A : PrimeAverage) (r : Nat.Primes) :
    Tendsto (fun X => A.avg X (obs r)) atTop (𝓝 (weight r)) := by
  apply CollisionLaw.mean_of_change A (b:=weight r • RootMoments.roots (gapPoly (2*r.val))) 2
  · intro p hp _
    simp [obs,show p≠2 by omega]
  · simp only [map_smul,smul_eq_mul]
    have pos : 0<2*r.val := by have := r.prop.pos; omega
    simpa only [mul_one] using (first_mean A _ (SplittingDensity.gap_degree pos).monic
      (fullGap_irreducible r.prop.pos)).const_mul (weight r)

theorem obs_mixed_mean (A : PrimeAverage) {i j : ℕ} (ij : i<j) {r s : Nat.Primes}
    (hr : r∈block i) (hs : s∈block j) :
    Tendsto (fun X => A.avg X (obs r * obs s)) atTop (𝓝 (weight r * weight s)) := by
  obtain ⟨lt,sep⟩ := member_separated ij hr hs
  have ri := member_large hr
  have sj := member_large hs
  have odd := s.prop.odd_of_ne_two (by omega)
  have cop := (Nat.coprime_primes s.prop r.prop).mpr (Ne.symm lt.ne)
  have mean := even_pair_mean A ri sj (r.prop.odd_of_ne_two (by omega)) odd
    (Nat.coprime_mul_iff_right.mpr ⟨odd.coprime_two_right,cop⟩) sep
  apply CollisionLaw.mean_of_change A (b:=(weight r*weight s) •
    (RootMoments.roots (gapPoly (2*r.val))*RootMoments.roots (gapPoly (2*s.val)))) 2
  · intro p hp _
    simp [obs,show p≠2 by omega]
    ring
  · simp only [map_smul,smul_eq_mul]
    simpa only [mul_one] using mean.const_mul (weight r*weight s)

def upper (r s : Nat.Primes) : ℕ → ℝ :=
  if r=s then 2 • obs r else (4*weight r*weight s) •
    (RootMoments.roots (half ℤ r.val)*RootMoments.roots (half ℤ s.val))

def upperMass (r s : Nat.Primes) := if r=s then 2*weight r else 4*weight r*weight s

theorem product_le (r s : Nat.Primes) (p : ℕ) (pr : p.Prime) :
    obs r p*obs s p ≤ upper r s p := by
  by_cases same : r=s
  · subst s
    simpa [upper,two_mul] using mul_le_mul_of_nonneg_right (obs_le_two r p pr) (obs_nonneg r p)
  simp only [upper,if_neg same,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  have lifting (t : Nat.Primes) : obs t p ≤ weight t*(2*RootMoments.roots (half ℤ t.val) p) := by
    unfold obs
    split_ifs with eq
    · exact mul_nonneg (weight_bounds t).1.le (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
    · let : Fact p.Prime := ⟨pr⟩
      have odd : (2:ZMod p)≠0 := by
        have lt : 2<p := by have := pr.two_le;omega
        have nd := Nat.not_dvd_of_pos_of_lt (by decide : 0<2) lt
        simpa using fun h => nd ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      exact mul_le_mul_of_nonneg_left (root_lifts odd _) (weight_bounds t).1.le
  calc
    _ ≤ _ := mul_le_mul (lifting r) (lifting s) (obs_nonneg s p) ((obs_nonneg r p).trans (lifting r))
    _ = _ := by ring

theorem upper_mean (A : PrimeAverage) (r s : Nat.Primes) :
    Tendsto (fun X => A.avg X (upper r s)) atTop (𝓝 (upperMass r s)) := by
  by_cases same : r=s
  · subst s
    simpa [upper,upperMass,two_mul] using (obs_mean A r).add (obs_mean A r)
  · have cop := (Nat.coprime_primes s.prop r.prop).mpr (fun eq => same (Subtype.ext eq.symm))
    simp only [upper,upperMass,if_neg same,map_smul,smul_eq_mul]
    simpa only [mul_one] using (half_pair_mean A r.prop.pos s.prop.pos cop).const_mul (4*weight r*weight s)

#print axioms obs_mixed_mean
#print axioms product_le
#print axioms upper_mean
end
end Erdos478.EvenGapBlocks
