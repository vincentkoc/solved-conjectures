import Erdos478LeastGapCoefficients

/-! Prime means of the coefficients of the nearest-return generating polynomial. -/
namespace Erdos478.ReturnSpectrum
open Finset SplittingDensity RootMoments Filter Topology
noncomputable section

def coeff (k p : ℕ) : ℝ := (layer p k).card

theorem coefficient_as_roots {k p : ℕ} (hp : p.Prime) (hk : 2≤k)
    (cut : max ((k+2)^(k^2)) k.factorial < p) :
    coeff k p=RootMoments.roots (gapPoly k) p := by
  let : Fact p.Prime := ⟨hp⟩
  have fac := (le_max_right _ _).trans_lt cut
  have ne : ¬(k<p ∧ k.factorial%p=1) := by
    intro h
    have eq := h.2
    rw [Nat.mod_eq_of_lt fac] at eq
    exact (Nat.one_lt_factorial.mpr hk).ne' eq
  have corr := LocalWitness.endpoint_correction k p
  rw [if_neg ne,add_zero] at corr
  unfold coeff
  rw [fixed_gap_layer hp (by omega) ((le_max_left _ _).trans_lt cut)]
  exact congrArg (fun n : ℕ => (n:ℝ)) corr.symm

theorem coefficient_mean (A : PrimeAverage) {k : ℕ} (hk : 2≤k) :
    Tendsto (fun X => A.avg X (coeff k)) atTop (𝓝 1) := by
  have irr := GapFamilies.irreducible_gap_rat (show 0<k by omega)
  have m := first_mean A (gapPoly k) (gap_degree (by omega)).monic (by simpa [gapPoly] using irr)
  have e := A.finite_change (a:=coeff k) (b:=RootMoments.roots (gapPoly k))
    (max ((k+2)^(k^2)) k.factorial) (fun _ h prime => coefficient_as_roots prime hk h)
  simpa only [sub_add_cancel,zero_add] using e.add m

def weighted (S : Finset ℕ) (w : ℕ → ℝ) : ℕ → ℝ := ∑ k∈S,w k • coeff k

theorem finite_weighted_mean (A : PrimeAverage) (S : Finset ℕ) (w : ℕ → ℝ) (valid : ∀ k∈S,2≤k) :
    Tendsto (fun X => A.avg X (weighted S w)) atTop (𝓝 (∑ k∈S,w k)) := by
  simp only [weighted,map_sum,map_smul,smul_eq_mul]
  exact tendsto_finsetSum _ fun k hk => by
    simpa only [mul_one] using (coefficient_mean A (valid k hk)).const_mul (w k)

#print axioms coeff
#print axioms coefficient_as_roots
#print axioms coefficient_mean
#print axioms weighted
#print axioms finite_weighted_mean
end
end Erdos478.ReturnSpectrum
