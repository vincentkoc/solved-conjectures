import HarmonicValuationCounts
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Constant digit cylinders obstruct natural densities of valuation tails -/

open Filter
open scoped Topology Classical

namespace EswarathasanLevineConjecture.ValuationLevels

def HasTailDensity (p k : ℕ) (L : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (tailCount p k N : ℝ)/N) atTop (𝓝 L)

theorem density_on_prefix {p k a : ℕ} {L : ℝ} (hp : p.Prime)
    (lo : p^k≤a) (hi : a<p^(k+1)) (hL : HasTailDensity p k L) :
    L=if a∈harmonicNumDivisibleSet p then (1:ℝ) else 0 := by
  have ha : 0<a := (pow_pos hp.pos _).trans_le lo
  have slope (m : ℕ) (hm : 0 < m) :
      Tendsto (fun j : ℕ => (tailCount p k (m*p^j) : ℝ)/(p:ℝ)^j)
        atTop (𝓝 (L*m)) := by
    have grow : Tendsto (fun j : ℕ => m*p^j) atTop atTop := by
      apply tendsto_atTop_mono (f:=fun j : ℕ => p^j)
      · intro j
        simpa using Nat.mul_le_mul_right (p^j) (show 1 ≤ m from hm)
      · exact tendsto_pow_atTop_atTop_of_one_lt hp.one_lt
    have lim := (hL.comp grow).mul_const (m:ℝ)
    apply lim.congr
    intro j
    change (tailCount p k (m*p^j) : ℝ)/(↑(m*p^j):ℝ)*m=_
    push_cast
    field_simp [show (m:ℝ)≠0 by exact_mod_cast hm.ne', show (p:ℝ)≠0 by exact_mod_cast hp.ne_zero]
  have lim := (slope (a+1) (by omega)).sub (slope a ha)
  let t : ℝ := if a∈harmonicNumDivisibleSet p then 1 else 0
  have const : Tendsto (fun _ : ℕ => t) atTop (𝓝 (L*((a+1:ℕ):ℝ)-L*a)) := by
    apply lim.congr
    intro j
    have c := cylinder_count hp lo hi j
    by_cases h : a∈harmonicNumDivisibleSet p
    · rw [if_pos h] at c
      simp only [c,Nat.cast_add,Nat.cast_pow]
      dsimp [t]
      rw [if_pos h]
      field_simp [show (p:ℝ)≠0 by exact_mod_cast hp.ne_zero]
      <;> ring
    · rw [if_neg h,add_zero] at c
      simp [c,t,h]
  have h := tendsto_nhds_unique const tendsto_const_nhds
  push_cast at h
  change L=t
  linarith

theorem first_prefix_absent {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p^k ∉ harmonicNumDivisibleSet p := by
  have one : 1∉harmonicNumDivisibleSet p := by
    rw [←positive_iff_mem hp (by decide)]
    simp [harmonic]
  have hpos := pow_pos hp.pos k
  have hdiv : p^k/p^k=1 := Nat.div_self hpos
  have eq := prefix_threshold hp (p^k) k (by rw [hdiv]; decide)
  rw [hdiv] at eq
  intro mem
  have pos := (positive_iff_mem hp hpos).mpr mem
  exact one (eq.mp (by omega))

theorem no_density_of_prefix {p k a : ℕ} (hp : p.Prime)
    (lo : p^k≤a) (hi : a<p^(k+1)) (ha : a∈harmonicNumDivisibleSet p) :
    ¬∃ L, HasTailDensity p k L := by
  rintro ⟨L,hL⟩
  have one := density_on_prefix hp lo hi hL
  have zero := density_on_prefix hp (le_refl (p^k))
    (Nat.pow_lt_pow_right hp.one_lt (by omega : k<k+1)) hL
  rw [if_pos ha] at one
  rw [if_neg (first_prefix_absent hp k)] at zero
  linarith

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.density_on_prefix
#print axioms EswarathasanLevineConjecture.ValuationLevels.first_prefix_absent
#print axioms EswarathasanLevineConjecture.ValuationLevels.no_density_of_prefix
