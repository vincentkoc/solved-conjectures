import HosoyaPrimeAtomSampleBound
import HosoyaPrimeAtomScale
import HosoyaPrimeAtomLocalTest

/-! A positive atom of the shifted prime-input law is equivalent to a
finite congruence condition, with a gap uniform in the offset and shifts. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Real Topology IndexDivisors ShiftedGcdLaw ShiftedPrimeTails
open CunninghamChain.PrimeSeedSieve
noncomputable section

theorem uniform_atom_gap (bv : BombieriVinogradov) {A d : ℕ} (ap : 0<A)
    (ret : A∣Nat.fib A) (ev : 2∣A) (dp : 0<d) :
    ∃ η : ℝ,0<η ∧ ∀ {c r k : ℕ},0<k → k^2∣A → (admissible A c r d k).Nonempty → η≤law c r d k := by
  have loss := (scaled_tail_limit A d).eventually_lt_const (show (0:ℝ)<1/2 by norm_num)
  obtain ⟨K,lower,est,small,big⟩ := (candidate_density_lower.and
    ((atom_lower_estimate bv).and (loss.and (eventually_ge_atTop 2)))).exists
  have kr : 1<(K:ℝ) := by exact_mod_cast (by omega : 1<K)
  have sp : 0<sieveScale K := by
    unfold sieveScale
    have := log_pos (show 1<(K:ℝ)^2 by nlinarith)
    positivity
  let D := (sieveScale K)^3*(A:ℝ)
  have tp : 0<D := by dsimp [D];positivity
  refine ⟨1/(2*D),by positivity,?_⟩
  intro c r k kp pad hit
  obtain ⟨a,ha⟩ := hit
  obtain ⟨lt,au,eq⟩ := mem_filter.mp ha
  have al := mem_range.mp lt
  have mass := (lower ap al ev c).trans (est ap ret al au pad kp dp eq)
  have ml : 1/D ≤ law c r d k+((d:ℝ)+1)*rankTail K := by
    simpa only [D,div_div] using mass
  have tight : ((d:ℝ)+1)*rankTail K < 1/(2*D) := by
    apply (lt_div_iff₀ (by positivity)).mpr
    dsimp only [D]
    change ((d:ℝ)+1)*rankTail K*A*(sieveScale K)^3 < 1/2 at small
    linarith only [small]
  have split : 1/D=2*(1/(2*D)) := by field_simp
  linarith only [ml,tight,split]

theorem atom_support_iff (bv : BombieriVinogradov) {A c r d k : ℕ} (ap : 0<A)
    (ret : A∣Nat.fib A) (ev : 2∣A) (dp : 0<d) (kp : 0<k) (pad : k^2∣A) :
    (0<law c r d k ↔ (admissible A c r d k).Nonempty) ∧
    ((witnesses c r d k).Infinite ↔ (admissible A c r d k).Nonempty) := by
  have kd := (dvd_pow_self k (by decide : (2:ℕ)≠0)).trans pad
  obtain ⟨η,pos,gap⟩ := uniform_atom_gap bv ap ret ev dp
  have sufficient (h : (admissible A c r d k).Nonempty) := pos.trans_le (gap kp pad h)
  exact ⟨⟨fun h => infinite_admissible ap ret kd (positive_infinite bv dp h),sufficient⟩,
    ⟨infinite_admissible ap ret kd,fun h => positive_infinite bv dp (sufficient h)⟩⟩

#print axioms uniform_atom_gap
#print axioms atom_support_iff
end
end Arxiv.«2211.10788».PrimeGcdAtoms
