import HosoyaSplitBoxEscape
import HosoyaSplitStephensUpper

/-! The density of a fixed prime-power source test is the reciprocal of
its complete splitting degree. These probabilities tend to zero with depth. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset Filter Polynomial Erdos478 Erdos478.RootMoments Erdos478.GapDensity
open PrimaryObstructions OddHosoyaAction DicksonDivisors
open scoped Classical Topology
noncomputable section

theorem source_full {p n : ℕ} [Fact p.Prime] (hn : 0<n) (large : cutoff n 1<p) :
    sourceTest n p ↔ fullAt n 1 p := by
  have big : 11<p := (le_max_right n 11).trans_lt ((le_max_left _ _).trans_lt large)
  have split_of (f : fullAt n 1 p) : IsSquare (5:ZMod p) := by
    have sp := (test_prime_roots_iff hn (by decide) large).mp f 1
    change (X^2-C (5:ZMod p)).Splits at sp
    obtain ⟨s,hs⟩ := sp.exists_eval_eq_zero (by rw [degree_X_pow_sub_C (by decide : 0<2)]; decide)
    exact (isSquare_iff_exists_sq _).mpr ⟨s,(show s^2=5 by simpa [sub_eq_zero] using hs).symm⟩
  have exact_at (L : Logs p) : fullAt n 1 p ↔ n∣coindex p := by
    simpa [fullAt,L.coindex_eq big] using tests_in_split_group (i:=1) (j:=n) (by decide) hn L (by simpa using large)
  constructor
  · rintro ⟨_,_,sq,d⟩
    obtain ⟨L⟩ := exists_logs big sq
    exact (exact_at L).mpr d
  · intro f
    have sq := split_of f
    obtain ⟨L⟩ := exists_logs big sq
    exact ⟨inferInstance,big,sq,(exact_at L).mp f⟩

def sourceDensity (d : ℕ) : ℝ := (Module.finrank ℚ (TestField d 1):ℝ)⁻¹

theorem source_share (pit : DegreeOnePrimeIdealTheorem) {d : ℕ} (hd : 0<d) :
    Tendsto (share (sourceTest d)) atTop (𝓝 (sourceDensity d)) := by
  apply share_of_mean pit
  apply CollisionLaw.mean_of_change (countingAverage pit)
    (b:=fun p => if fullAt d 1 p then (1:ℝ) else 0) (cutoff d 1) _
  · apply (full_family_mean (countingAverage pit) (tests ℤ d 1) (tests_good hd (by decide))).congr
    intro X
    apply congrArg ((countingAverage pit).avg X)
    funext p
    by_cases h : fullAt d 1 p <;> simp only [fullAt] at h <;> simp [fullAt,h]
  · intro p large pr
    let : Fact p.Prime := ⟨pr⟩
    simp only [source_full hd large]

private theorem degree_at_conductor (i j t : ℕ) (hi : 0 < i) (hj : 0 < j) (ht : i*j=t) :
    Module.finrank ℚ (TestField t i)*(((if 4∣t then 2 else 1)*
      (if Even i ∧ 11∣t then 2 else 1))*(if 5∣t then 2 else 1)) =
    2*i^2*j*t.totient := by
  subst t
  exact testField_degree hi hj

theorem sourceDensity_bound {d : ℕ} (hd : 0<d) :
    0 ≤ sourceDensity d ∧ sourceDensity d ≤ 2/(d:ℝ) := by
  have eq := degree_at_conductor 1 d d (by decide) hd (one_mul d)
  have odd : ¬Even (1:ℕ) := by decide
  simp only [one_pow,mul_one,odd,false_and,if_false,Nat.mul_assoc] at eq
  have bound : d≤Module.finrank ℚ (TestField d 1)*2 := by
    have pos := Nat.totient_pos.mpr hd
    have low : d≤d*d.totient := Nat.le_mul_of_pos_right _ pos
    split_ifs at eq <;> norm_num at eq <;> omega
  have dp : (0:ℝ)<d := by exact_mod_cast hd
  have fp : (0:ℝ)<Module.finrank ℚ (TestField d 1) := by
    exact_mod_cast (show 0<Module.finrank ℚ (TestField d 1) by omega)
  refine ⟨inv_nonneg.mpr fp.le,?_⟩
  rw [sourceDensity,←one_div,div_le_div_iff₀ fp dp,one_mul,mul_comm]
  exact_mod_cast bound

theorem prime_source_density_value {q : ℕ} (pr : q.Prime) (big : 11<q) :
    sourceDensity q = (2*(q:ℝ)*(q-1))⁻¹ := by
  have no (b : ℕ) (lo : 1<b) (hi : b<q) : ¬b∣q := by
    intro d
    rcases pr.eq_one_or_self_of_dvd b d with eq|eq <;> omega
  have eq := degree_at_conductor 1 q q (by decide) pr.pos (one_mul q)
  simp [no 4 (by decide) (by omega),no 5 (by decide) (by omega),no 11 (by decide) big,
    Nat.totient_prime pr] at eq
  rw [sourceDensity,eq]
  push_cast [Nat.one_le_of_lt pr.one_lt]
  <;> ring

#print axioms prime_source_density_value
#print axioms source_full
#print axioms source_share
#print axioms sourceDensity_bound
end
end Arxiv.«2211.10788».HosoyaSplitDensity
